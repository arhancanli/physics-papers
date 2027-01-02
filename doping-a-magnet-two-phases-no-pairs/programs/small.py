# Exact lowest energies of small systems against the theorems. Written from the statements. Floating point.
# Six states per unit: 0 = s, 1,2,3 = triplet, 4 = +, 5 = -.  H = - sum_bonds ( M3 + v M2 ),
#   M3: ss<->aa, sa<->as (a=1,2,3);  M2: ss<->(+-),(-+), s+<->+s, s-<->-s ;  all entries 1. Blocked ("inert") units are left out.
import sys, resource, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
from itertools import combinations, product
what = sys.argv[1]; ok = True
def check(name, good, text=""):
    global ok; ok &= bool(good); print(("ok    " if good else "FAIL  ") + name, text, flush=True)
def peak(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (2 ** 20 if sys.platform == "darwin" else 2 ** 10)
DIG = {}
def digits(M):
    if M not in DIG:
        x = np.arange(6 ** M, dtype=np.int32); DIG.clear(); DIG[M] = np.array([((x // 6 ** k) % 6).astype(np.int8) for k in range(M)])
    return DIG[M]
class Sector:
    """charge Q and parities of the three colours; matrices of sum w*M3 and sum w*M2 over the bonds"""
    def __init__(s, M, bonds, Q, par):
        d = digits(M); keep = ((d == 4).sum(0, dtype=np.int8) - (d == 5).sum(0, dtype=np.int8)) == Q
        for a in (1, 2, 3): keep &= ((d == a).sum(0, dtype=np.int8) & 1) == par[a - 1]
        s.x = np.flatnonzero(keep).astype(np.int32); s.n = len(s.x); s.d = d[:, s.x]; s.M = M; s.bonds = bonds
    def part(s, kind, bonds=None):
        R, C, W = [], [], []
        for b in (bonds or s.bonds):
            i, j = b[:2]; w = b[2] if len(b) > 2 else 1.0; di, dj = s.d[i], s.d[j]; pi, pj = 6 ** i, 6 ** j
            for a, c in (((1, 1), (2, 2), (3, 3)) if kind == 3 else ((4, 5), (5, 4))):           # ss -> ac
                k = np.flatnonzero((di == 0) & (dj == 0)); R.append(np.searchsorted(s.x, s.x[k] + a * pi + c * pj)); C.append(k); W.append(np.full(len(k), w))
            for a in ((1, 2, 3) if kind == 3 else (4, 5)):                                       # s a -> a s
                k = np.flatnonzero((di == 0) & (dj == a)); R.append(np.searchsorted(s.x, s.x[k] + a * pi - a * pj)); C.append(k); W.append(np.full(len(k), w))
        A = sp.csr_matrix((np.concatenate(W), (np.concatenate(R), np.concatenate(C))), (s.n, s.n)); return A + A.T
def low(A):
    """lowest eigenvalue of -A"""
    n = A.shape[0]
    if A.nnz == 0: return 0.0
    if n <= 300: return float(-np.linalg.eigvalsh(A.toarray())[-1])
    return float(-sl.eigsh(A, k=1, which="LA", tol=1e-11, ncv=14, v0=np.ones(n), return_eigenvectors=False)[0])
PAR = [(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1)]                                               # the others follow by exchange of the colours
def energies(M, bonds, vs, Qs):
    """E[v][Q] on the graph (M units, bonds)"""
    E = {v: {} for v in vs}
    for Q in Qs:
        best = {v: 0.0 if (M == 0 or not bonds) else 9e9 for v in vs}
        if M and bonds and abs(Q) <= M:
            for par in PAR:
                S = Sector(M, bonds, Q, par)
                if S.n == 0: continue
                A3, A2 = S.part(3), S.part(2)
                for v in vs: best[v] = min(best[v], low(A3 + v * A2))
        for v in vs: E[v][Q] = best[v]
    return E
def sub(free, bonds):
    p = {x: k for k, x in enumerate(free)}; return [(p[a], p[b]) for a, b in bonds if a in p and b in p]
def boundary(A, bonds): return sum((a in A) != (b in A) for a, b in bonds)
def constants(g, s, z, v):
    """sigma, a, b, v' for a graph with z neighbours: sigma = s/z on the cube (mean of 3 directions) and s/2 on a ring"""
    sig = s / z; a = g - z * sig; b = z * v; k2 = a * a - 2 * a * b
    return sig, a, b, (2 * a * v / (a + k2 ** .5) if k2 > 0 and a > 0 else 9.0)

if what == "kernel":                                                                            # the kernel of a layer: symmetric and real for all five colours
    E6 = np.eye(6); ket = lambda a: E6[:, [a]]; r = 2 ** -.5
    vec = [None, ket(1), ket(2), ket(3), r * (ket(4) + ket(5)), (ket(4) - ket(5)) / (1j * 2 ** .5)]
    n = [None] + [ket(0) @ vec[a].conj().T + vec[a] @ ket(0).T for a in range(1, 6)]
    Dst = 2 ** .5 * (ket(4) @ ket(0).T + ket(0) @ ket(5).T)
    check("n_4 + i n_5 = D*", np.allclose(n[4] + 1j * n[5], Dst)); I = np.eye(6); rng = np.random.default_rng(3); v = .4; H = np.zeros((36, 36), complex)
    for a in range(1, 6): H -= (1 if a < 4 else v) * np.kron(n[a], n[a])
    w, Y = np.linalg.eigh(H); on = lambda A, x: np.kron(A, I) if x == 0 else np.kron(I, A)
    def ker(left, right):
        ev = sorted(left + right, key=lambda e: e[0]); T = np.eye(36, dtype=complex); t = 0
        for e in ev + [(2.0, None)]:
            T = (Y * np.exp(-(e[0] - t) * w)) @ Y.conj().T @ T; t = e[0]
            if e[1] is not None: T = e[1] @ T
        return np.trace(T)
    worst = 0; wrong = 0; big = 0
    for it in range(300):
        mk = lambda: [(rng.uniform(0, 2), (int(rng.integers(4, 6)) if rng.random() < .7 else int(rng.integers(1, 4))), int(rng.integers(0, 2))) for _ in range(rng.integers(1, 4))]
        L, R = mk(), mk(); f = lambda S: [(t, on(n[a], x)) for t, a, x in S]; k1, k2 = ker(f(L), f(R)), ker(f(R), f(L)); worst = max(worst, abs(k1 - k2), abs(k1.imag)); big = max(big, abs(k1))
        two = lambda a: [(float(t), on(n[a], 0)) for t in sorted(rng.uniform(0, 2, 2))]; p, q = two(1), two(4)
        sw = lambda S, a: [(t, on(n[a], 0)) for t, _ in S]; wrong = max(wrong, abs(ker(p, q) - ker(sw(q, 1), sw(p, 4))))
    check("k(tau,tau') = k(tau',tau), real, 300 random event sets with colours 1 to 5", worst < 1e-9 and big > 1, "worst %.1e, largest value %.2f" % (worst, big))
    check("control: with n_1 for the left and n_4 for the right events the kernel is not symmetric", wrong > 1e-2, "%.2f" % wrong)

if what == "ring":
    for L in (4, 6):
        B = [(x, (x + 1) % L) for x in range(L)]; vs = [.02, .05, .1, .3, .7, .9]
        E = energies(L, B, vs, range(0, L + 1)); film = {l: energies(l, [(x, x + 1) for x in range(l - 1)], vs, [0]) for l in range(1, L)}
        for v in vs:
            g = -E[v][0] / L; sl_ = {l: l * g + film[l][v][0] for l in film}; s = min(sl_[1], sl_[2]); sig, a, b, vp = constants(g, s, 2, v)
            check("ring %d v=%.2f: s(l) >= min(s(1),s(2)) >= 0" % (L, v), s > 0 and all(x >= s - 1e-9 for x in sl_.values()))
            least = min(E[v][Q] - E[v][0] - g * Q for Q in range(1, L))
            if vp < sig:
                lo = 9e9; cnt = 0
                for k in range(0, L):
                    for I in combinations(range(L), k):
                        if k and 0 not in I: continue
                        free = [x for x in range(L) if x not in I]; Ei = energies(len(free), sub(free, B), [v], range(0, len(free) + 1)) if k else {v: E[v]}
                        for Q in range(0, L - k + 1):
                            m = 0 if Q + k in (0, L) else 2; lo = min(lo, Ei[v][Q] - E[v][0] - g * (Q + k) - (sig - vp) * m); cnt += 1
                check("ring %d v=%.2f: E(I,Q) >= E_0 + g(|I|+Q) + t m, all I and Q" % (L, v), lo > -1e-9, "t m = %.3f, least E(Q)-E_0-gQ = %.3f, %d cases" % (2 * (sig - vp), least, cnt))
            else: print("      ring %d v=%.2f: condition not met, least E(Q)-E_0-gQ = %.3f" % (L, v, least))
            if v == .9: check("control: ring %d, v = .9 > g/2: the inequality is broken" % L, least < 0 and 2 * v > g)

CB = [(x, x ^ (1 << k)) for x in range(8) for k in range(3) if not x >> k & 1]
if what in ("cube", "cubeS"):
    R4 = [(0, 1), (1, 2), (2, 3), (3, 0)]; m = {k: min(boundary(set(A), CB) for A in combinations(range(8), k)) for k in range(9)}
if what == "cube":                                                                              # cube of 8 units, 3 neighbours each: sigma = s(1)/3, b = 3v
    vs = [1 / 15, .3, .45, .58, .62, .7]; E = energies(8, CB, vs, range(0, 9)); G1 = energies(4, R4, vs, [0])
    for v in vs:
        g = -E[v][0] / 8; s = g + G1[v][0] / 4; sig, a, b, vp = constants(g, s, 3, v); ex = [E[v][Q] - E[v][0] - g * Q for Q in range(9)]
        print("      cube v=%.3f: g=%.4f s=%.4f sigma=%.4f v'=%.4f  E(Q)-E_0-gQ:" % (v, g, s, sig, vp), " ".join("%.3f" % e for e in ex))
        if vp < sig: check("cube v=%.3f: E(Q) >= E_0 + gQ + t m(Q)" % v, all(ex[Q] >= (sig - vp) * m[Q] - 1e-8 for Q in range(9)))
        check("cube v=%.3f: E(7) = -3v, and broken at Q = 7 exactly if 3v > g" % v, abs(E[v][7] + 3 * v) < 1e-9 and (ex[7] < 0) == (3 * v > g))
    check("control: at v = .70 the inequality is broken", min(E[.7][Q] - E[.7][0] * (1 - Q / 8) for Q in range(9)) < -.01)
    v = 1 / 15; g = -E[v][0] / 8; sig, a, b, vp = constants(g, g + G1[v][0] / 4, 3, v); lo = 9e9
    for I in ((0,), (0, 1), (0, 3), (0, 7)):
        free = [x for x in range(8) if x not in I]; Ei = energies(len(free), sub(free, CB), [v], range(0, len(free) + 1))
        lo = min([lo] + [Ei[v][Q] - E[v][0] - g * (Q + len(I)) - (sig - vp) * m[Q + len(I)] for Q in Ei[v]])
    check("cube v=1/15 with one or two inert units: E(I,Q) >= E_0 + g(|I|+Q) + t m(|I|+Q)", lo > -1e-8, "least excess %.4f" % lo)
if what == "cubeS":                                                                             # Lemma S direction by direction for all blocked sets
    perm = [[sum(((x >> p[k] & 1) ^ f[k]) << k for k in range(3)) for x in range(8)] for p in ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)) for f in product((0, 1), repeat=3)]
    vs = [1 / 15, .5, 1.0]; seen = {}; worst = {v: 9e9 for v in vs}; broken = {v: 0 for v in vs}
    full = energies(8, CB, vs, [0]); G1 = energies(4, R4, vs, [0])
    for R in product((0, 1), repeat=8):
        R = frozenset(x for x in range(8) if R[x]); key = min(tuple(sorted(p[x] for x in R)) for p in perm)
        if not R or len(R) == 8: continue
        if key not in seen:
            free = [x for x in range(8) if x not in key]; seen[key] = energies(len(free), sub(free, CB), vs, [0])
        for v in vs:
            g = -full[v][0] / 8; s = g + G1[v][0] / 4
            for k in range(3):
                mixed = sum(((a in R) != (c in R)) for a, c in CB if a ^ c == 1 << k); ex = seen[key][v][0] + g * (8 - len(R)) - s * mixed
                worst[v] = min(worst[v], ex); broken[v] += ex - .02 * s * mixed < -1e-9
    for v in vs: check("cube, all 254 blocked sets, each direction, v=%.3f: E(free) >= -g|free| + s(1)(mixed lines)" % v, worst[v] > -1e-9, "least excess %.1e, classes %d" % (worst[v], len(seen)))
    check("control: with s(1) raised by 2 per cent it is broken", all(broken[v] > 0 for v in vs), str([broken[v] for v in vs]))

if what == "order":                                                                             # the two operator inequalities behind the theorem on fixed doping, ring of 6 units
    L = 6; B = [(x, (x + 1) % L) for x in range(L)]; v = .05; E = energies(L, B, [v], range(0, 7))[v]; g = -E[0] / L
    s = min(g, 2 * g - (3 + 2 * v * v) ** .5); sig, a, b, vp = constants(g, s, 2, v)
    for n in (2, 3):
        J = {r: max(0, n - abs(r)) / n ** 2 for r in range(-2, 4)}; c = sum(J[r] * abs(r) for r in J if abs(r) < 3) / 2; cub = [[(x + k) % L for k in range(n)] for x in range(L)]
        pairs = [(x, y, 2 * J[min(y - x, L - y + x)]) for x in range(L) for y in range(x + 1, L) if min(y - x, L - y + x) < n]
        for dl, must in ((.02, True), (.05, True), (5., False)):
            e1, e2 = 9e9, 9e9
            for Q in range(-L, L + 1):
                for par in PAR:
                    S = Sector(L, B, Q, par)
                    if S.n == 0: continue
                    A = S.part(3) + v * S.part(2); up = S.d == 4; F = sum(np.all(up[c_], axis=0).astype(float) for c_ in cub)
                    e1 = min(e1, low(A + dl * S.part(2, pairs)) + g * L - g * abs(Q))
                    if Q >= 0: e2 = min(e2, low(A - sp.diags(dl * F)) + g * L - (g + dl) * Q)
            if must:
                bd = 2 * v + 2 * dl; kd = (a * a - 2 * a * bd) ** .5; c1 = (v + 2 * c * dl) * 2 * a / (a + kd) <= sig; r1 = -2 * dl / n * a / kd * L
                check("n=%d delta=%.2f: H - delta K' >= E_0 + g|Q| - c, pair order" % (n, dl), c1 and e1 >= r1 - 1e-9, "%.4f >= %.4f" % (e1, r1))
                check("n=%d delta=%.2f: H + delta (filled intervals) >= E_0 + (g+delta) Q" % (n, dl), dl * (n - 1) <= sig - vp and e2 >= -1e-9, "least excess %.1e" % e2)
            else: check("control: n=%d, delta=5: both are broken" % n, e1 < -1 and e2 < -1, "%.2f %.2f" % (e1, e2))
print("peak memory %.0f MB" % peak()); print("ALL OK" if ok else "FAILED"); sys.exit(0 if ok else 1)
