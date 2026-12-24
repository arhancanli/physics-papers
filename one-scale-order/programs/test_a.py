"""Program A. Small systems, exact diagonalisation in floating point.  States are integers (bit strings) and matrices are filled
term by term.  Tests of the inequalities of the paper, with controls that must fail.  usage: python3 -I -B test_a.py [quick]"""
import itertools, math, sys
import numpy as np
from scipy.linalg import eigh
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import eigsh

rng = np.random.default_rng(20261224)
bad = 0
def report(name, ok, text):
    global bad
    if not ok: bad += 1
    print(("ok      " if ok else "VIOLATED ") + name + ": " + text, flush=True)

# ---------- hard-core bosons -------------------------------------------------------------------------------------------------------------
def sector(n, N): return [sum(1 << i for i in c) for c in itertools.combinations(range(n), N)]
def hop_matrix(n, N, t, sparse=False):
    """matrix of sum_{x != y} t[x,y] b*_x b_y on N particles; t may be complex"""
    S = sector(n, N); ix = {s: i for i, s in enumerate(S)}; r, c, v = [], [], []
    for j, s in enumerate(S):
        for y in range(n):
            if s >> y & 1:
                for x in range(n):
                    if not s >> x & 1 and t[x, y] != 0:
                        r.append(ix[s ^ (1 << y) ^ (1 << x)]); c.append(j); v.append(t[x, y])
    m = coo_matrix((v, (r, c)), shape=(len(S), len(S)))
    return m.tocsr() if sparse else m.toarray()
def occ(n, N): return np.array([[s >> x & 1 for x in range(n)] for s in sector(n, N)], float)
def number_op(n, N, cell):
    """N_c = |c|^-2 sum_{x,y in c} b*_x b_y"""
    t = np.zeros((n, n)); t[np.ix_(cell, cell)] = 1
    return (hop_matrix(n, N, t - np.diag(np.diag(t))) + np.diag(occ(n, N)[:, cell].sum(1))) / len(cell) ** 2
def fsqrt(A):
    w, v = np.linalg.eigh((A + A.T) / 2); return (v * np.sqrt(np.maximum(w, 0))) @ v.T

def one_model(wrong=False):
    n = int(rng.integers(6, 9)); N = int(rng.integers(2, n - 1)); half = n // 2
    c, cp = list(range(half)), list(range(half, 2 * half))
    t = np.triu(rng.exponential(1, (n, n)) * (rng.random((n, n)) < .5), 1); t = t + t.T
    if wrong: t = -t
    diag = occ(n, N) @ rng.normal(0, 1, n)
    vv = np.triu(rng.normal(0, 1, (n, n)), 1); o = occ(n, N); diag = diag + np.einsum("ix,xy,iy->i", o, vv, o)
    lam = float(rng.exponential(.3)) + .02
    y = np.zeros((n, n)); y[np.ix_(c, cp)] = 1 / (len(c) * len(cp))
    Y = hop_matrix(n, N, y); Rm = Y + Y.T; H = -hop_matrix(n, N, t) + np.diag(diag) - lam * Rm
    w, v = np.linalg.eigh(H); E, psi = w[0], v[:, 0]
    margin = min(np.linalg.eigvalsh(H + lam * Rm - lam * (np.exp(1j * p) * Y + np.exp(-1j * p) * Y.T))[0] - E for p in np.linspace(.1, math.pi, 8))
    if wrong: return margin, 0, 0, 0
    D = 1j * (Y - Y.T); e = lambda X: float(np.real(np.vdot(X @ psi, H @ (X @ psi) - E * (X @ psi))))
    D2 = float(np.linalg.norm(D @ psi) ** 2); eD = e(D)
    r1 = max(lam * (2 * math.sin(p) * D2 - 2 * (1 - math.cos(p))) - eD for p in np.linspace(.02, 1.5, 40))      # Step 1: must be <= 0
    Nc, Np = number_op(n, N, c), number_op(n, N, cp); r2 = -9; r3 = -9
    for eta in (.05, .2, .6):
        B = fsqrt(Nc @ Np + eta ** 2 * np.eye(len(H))); X = Rm / 2 - B; vv_ = X @ psi; ww = (B + Rm / 2) @ vv_
        r2 = max(r2, -float(vv_ @ (Rm @ vv_)) - e(X) / (2 * lam))                                                # Step 2: <= 0
        r3 = max(r3, np.linalg.norm(vv_) - np.linalg.norm(ww) / eta - math.sqrt(max(e(X), 0) / (4 * lam * eta)))  # Step 3: <= 0
    return margin, r1, r2, r3
def part_phases(k):
    a = np.array([one_model() for _ in range(k)]); b = np.array([one_model(True) for _ in range(k)])
    report("phase between two cells, bosons", a[:, 0].min() > -1e-10, f"{k} random models, smallest change of the ground energy {a[:,0].min():.3e}")
    report("steps 1, 2, 3 for two cells", a[:, 1:].max() < 1e-10, f"largest left minus right side {a[:,1].max():.2e} {a[:,2].max():.2e} {a[:,3].max():.2e}")
    report("control: hops of the wrong sign", b[:, 0].min() < -1e-3, f"CONTROL REFUSED as it must be, change of the energy down to {b[:,0].min():.3f}")

# ---------- one scale, by comparison of ground energies ----------------------------------------------------------------------------------
def ring_dist(n): return np.array([[min((x - y) % n, (y - x) % n) for y in range(n)] for x in range(n)])
def one_scale(k):
    worst = 9; vac = 0; order = 9
    for _ in range(k):
        n = int(rng.integers(8, 11)); N = int(rng.integers(2, n - 1)); s = int(rng.integers(2, n // 2 + 1)); d = ring_dist(n)
        K, al = float(rng.uniform(.05, .6)), float(rng.uniform(1.5, 5)); t = (d == 1) * 1. + K * (d > 0) * (1. + d) ** -al
        pen = np.zeros((n, n))
        for a in range(n):
            c = [(a + i) % n for i in range(s)]; pen[np.ix_(c, c)] += 1 / s / n
        o = pen - np.diag(np.diag(pen)); delta = K * (1. + s - 1) ** -al * s * .999 * n / n
        Tn = hop_matrix(n, N, t); O = hop_matrix(n, N, o) * n / s + np.eye(len(Tn)) * N / s                      # = V times mean of <N_c>
        assert ((t - delta * o * n / s)[d > 0] >= 0).all()
        f = lambda A: np.linalg.eigh(A)
        w0, v0 = f(-Tn); w1, v1 = f(-Tn + delta * O); od = float(v1[:, 0] @ O @ v1[:, 0]) / n
        n0 = float(v1[:, 0] @ (hop_matrix(n, N, 1. - np.eye(n)) @ v1[:, 0]) + N) / n ** 2; order = min(order, od - n0)
        oc = occ(n, N); W = np.diag(sum(rng.normal() * (oc[:, x] - .5) * (oc[:, (x + 1) % n] - .5) + rng.normal() * oc[:, x] for x in range(n)))
        eps = float(rng.uniform(.01, 1)); w, v = f(-Tn + eps * W); psi = v[:, 0]
        chi = (float(psi @ (-Tn @ psi)) - w0[0]) / n; low = float(psi @ O @ psi) / n
        worst = min(worst, low - (od - chi / delta)); vac = min(vac, low - od)
    report("order on one scale for states of low energy", worst > -1e-10 and order > -1e-10, f"{k} rings, smallest margin {worst:.3e}; order in blocks minus n_0 at least {order:.3e}")
    report("control: the same without the term chi/delta", vac < -1e-3, f"CONTROL REFUSED as it must be, margin down to {vac:.3f}")

# ---------- the bound for all modes on the torus of side 3 (d=3), with small extra hops --------------------------------------------------
def torus_t(L, d, extra):
    P = list(itertools.product(range(L), repeat=d)); n = len(P); t = np.zeros((n, n))
    for i, p in enumerate(P):
        for j, q in enumerate(P):
            if i != j:
                r = [min((a - b) % L, (b - a) % L) for a, b in zip(p, q)]; t[i, j] = (sum(r) == 1) + extra * (1 + math.sqrt(sum(x * x for x in r))) ** -4
    return P, t
def ground(n, N, t):
    m = -hop_matrix(n, N, t, sparse=True).astype(float)
    if m.shape[0] < 1200: w, v = np.linalg.eigh(m.toarray()); return w[0], v[:, 0]
    w, v = eigsh(m, k=1, which="SA", tol=1e-11, v0=np.ones(m.shape[0])); return w[0], v[:, 0]
def modes(L, d, N, extra, energies):
    P, t = torus_t(L, d, extra); n = len(P); j1 = extra * sum((1 + np.linalg.norm([min(a, L - a) for a in p])) ** -4. for p in P if any(p))
    E, psi = energies(N); S = sector(n, N); ix = {s: i for i, s in enumerate(S)}; G = np.zeros(n); Z = np.zeros(n)
    for i, s in enumerate(S):
        z0 = 1 - 2 * (s & 1)
        for x in range(n):
            Z[x] += psi[i] ** 2 * z0 * (1 - 2 * (s >> x & 1))
            if s & 1 and (x == 0 or not s >> x & 1): G[x] += psi[i] * psi[ix[s ^ 1 ^ (1 << x)] if x else i]
    rho = N / n; zb = abs(1 - 2 * rho); nn = P.index((1,) + (0,) * (d - 1)); g = G[nn]; r = [np.array(p) * 2 * math.pi / L for p in P]
    a = np.array([sum(G[i] * math.cos(np.dot(k, P[i])) for i in range(n)) for k in r])
    w = np.array([sum(math.sin(c) ** 2 for c in k) for k in r]); C = np.array([sum(math.cos(c) for c in k) / d for k in r])
    M = 4 * d * g - 2 * d * C * (zb ** 2 - 4 * g ** 2) + 2 * d * zb * g / rho + 3 * j1
    zz = Z[nn] - ((1 - 2 * rho) ** 2 - 4 * g ** 2); Mm = M[(C >= 0) & (w > 1e-9)].max(); lhs = (w * a ** 3)[C >= 0].sum(); return zz, d / 4 * Mm * n * g - lhs, G.min()
def part_modes(quick):
    res = []; conv = []
    for L, d, Ns, ex in ([(3, 3, (2, 3), 0.), (3, 3, (2, 3), .2)] if quick else [(3, 3, (2, 3, 4), 0.), (3, 3, (2, 3, 4), .2), (4, 2, (3, 4, 6, 8), .1), (3, 2, (2, 3, 4), .3)]):
        cache = {}; P, t = torus_t(L, d, ex)
        en = lambda N: cache.setdefault(N, ground(len(P), N, t)) if N not in cache else cache[N]
        for N in Ns: res.append(modes(L, d, N, ex, en))
        top = max(Ns); conv += [en(N + 1)[0] + en(N - 1)[0] - 2 * en(N)[0] for N in range(1, top)]
    q = np.array(res)
    report("two copies: zz inequality, sum over the modes, G >= 0", q.min() > -1e-9, f"{len(q)} tori, smallest margins {q[:,0].min():.3e} {q[:,1].min():.3e} {q[:,2].min():.3e}")
    report("two copies: energy strictly convex in the number of particles", min(conv) > 1e-6, f"{len(conv)} second differences, smallest {min(conv):.4f}")
    n = 6; t = (ring_dist(n) == 1) * 1.; e = [0.]                                                               # control: ring with an attraction between neighbours
    for N in range(1, n): oc = occ(n, N); e.append(np.linalg.eigvalsh(-hop_matrix(n, N, t) - 4 * np.diag(sum(oc[:, x] * oc[:, (x + 1) % n] for x in range(n))))[0])
    s = min(e[i + 1] + e[i - 1] - 2 * e[i] for i in range(1, n - 1))
    report("control: convexity with an attraction between neighbours", s < -1e-6, f"CONTROL REFUSED as it must be, second difference {s:.4f}")

# ---------- electrons --------------------------------------------------------------------------------------------------------------------
class Electrons:
    """M up and M down on n sites: product of two bit strings; matrices from one-spin matrices with signs"""
    def __init__(s, n, M):
        s.n, s.M = n, M; s.S = sector(n, M); s.ix = {a: i for i, a in enumerate(s.S)}; s.m = len(s.S); s.id = np.eye(s.m)
        s.nu = np.array([[a >> x & 1 for x in range(n)] for a in s.S], float)
    def one(s, x, y):
        k = np.zeros((s.m, s.m))
        for j, a in enumerate(s.S):
            if a >> y & 1:
                b = a ^ (1 << y); sg = bin(a & ((1 << y) - 1)).count("1")
                if not b >> x & 1: k[s.ix[b | 1 << x], j] = (-1) ** (sg + bin(b & ((1 << x) - 1)).count("1"))
        return k
    def ham(s, hop, U, V, pair):
        """hop, U, V, pair: matrices; -sum hop c*c - sum U_xy n_up n_dn - sum_{x<y} V n n(equal spins) - sum pair b*b"""
        n = s.n; T = sum(-hop[x, y] * s.one(x, y) for x in range(n) for y in range(n) if x != y and hop[x, y] != 0) + 0. * s.id
        T = T - np.diag(np.einsum("ix,xy,iy->i", s.nu, np.triu(V, 1), s.nu))
        H = np.kron(T, s.id) + np.kron(s.id, T) - np.diag((s.nu @ U @ s.nu.T).ravel())
        for x in range(n):
            for y in range(n):
                if x != y and pair[x, y] != 0: k = s.one(x, y); H = H - pair[x, y] * np.kron(k, k)
        return H
def part_electrons(k):
    def model(flux=False, vbig=False):
        n = int(rng.integers(4, 6)); M = int(rng.integers(1, 3)); e = Electrons(n, M)
        h = np.triu(rng.normal(0, 1, (n, n)), 1); h = h + h.T
        if flux: h = np.triu(np.exp(2j * math.pi * rng.random((n, n))), 1); h = h + h.conj().T
        a = rng.normal(0, 1, (n, n)); U = a @ a.T * .7; J = np.triu(rng.exponential(.3, (n, n)), 1); J = J + J.T
        if vbig: U = rng.normal(0, 3, (n, n)); U = U + U.T; J = J * 0
        c, cp = [0, 1], [2, 3]; lam = float(rng.uniform(.1, 1)); y = np.zeros((n, n)); y[np.ix_(c, cp)] = .25
        V = np.zeros((n, n)) if vbig else np.triu(rng.normal(0, 1, (n, n)), 1)
        H = e.ham(h, U, V, J); Y = sum(y[a_, b_] * np.kron(e.one(a_, b_), e.one(a_, b_)) for a_ in c for b_ in cp)
        E = np.linalg.eigvalsh(H - lam * (Y + Y.T))[0]
        return min(np.linalg.eigvalsh(H - lam * (np.exp(1j * p) * Y + np.exp(-1j * p) * Y.T))[0] - E for p in (.3, 1.2, 2.2, math.pi))
    a = [model() for _ in range(k)]; b = [model(flux=True) for _ in range(k)]; c = [model(vbig=True) for _ in range(6 * k)]
    report("phase between two cells, electrons", min(a) > -1e-10, f"{k} random models, smallest change of the ground energy {min(a):.3e}")
    report("control: complex hopping of single electrons", min(b) < -1e-4, f"CONTROL REFUSED as it must be, change down to {min(b):.4f}")
    report("control: matrix U_xy not positive semidefinite", min(c) < -1e-4, f"CONTROL REFUSED as it must be, change down to {min(c):.4f}")
def part_energy():
    """|E_el + UM + zJM - J E_pairs| U^2/(t^3 V) on a graph with triangles (5 sites, ring plus two chords) and on the square with one diagonal"""
    worst = 0; q = 0; no = 0; odd = 0
    for n, edges in ((4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]), (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2)])):
        A = np.zeros((n, n)); r = np.zeros((n, n))
        for x, y in edges: A[x, y] = A[y, x] = 1
        r = .3 * (np.ones((n, n)) - np.eye(n)) * rng.random((n, n)); r = (r + r.T) / 2
        for M in (1, 2):
            e = Electrons(n, M); deg = A.sum(0)
            for U in (20., 40., 80., 160.):
                J = 2 / U
                for V1, tag in ((1 / U, 1), (0., 0)):
                    H = e.ham(A, U * np.eye(n) + V1 * A, V1 * A, J * r); w, v = eigh(H, subset_by_index=[0, 0]); psi = v[:, 0]
                    Hb = -J * hop_matrix(n, M, A + r) - J * np.diag(occ(n, M) @ deg); Ep = np.linalg.eigvalsh(Hb)[0]; err = abs(w[0] + U * M - Ep) * U ** 2 / n
                    if tag:
                        worst = max(worst, err); p2 = (psi ** 2).reshape(e.m, e.m); Qx = [sum(p2[i, j] * (e.nu[i, x] != e.nu[j, x]) for i in range(e.m) for j in range(e.m)) for x in range(n)]
                        q = max(q, max(Qx) * U ** 2)
                        for x, y in edges[:3]:
                            k1 = e.one(x, y) + e.one(y, x); kb = np.kron(k1, e.id) + np.kron(e.id, k1); odd = max(odd, abs(psi @ kb @ psi) - 4 * math.sqrt(max(Qx[x], 0)))
                    elif M == 2: no = max(no, err)
    report("electrons against pairs: energy", worst < 25, f"largest |difference| U^2/(t^3 V) = {worst:.2f} for U/t = 20 to 160")
    report("broken pairs", q < 40 and odd <= 0, f"largest <Q_x> (U/t)^2 = {q:.2f}; |<k_b>| - 4 <Q_x>^(1/2) at most {odd:.3f}")
    report("control: the same with V_1 = 0", no > 25, f"CONTROL REFUSED as it must be, {no:.1f}")
def part_current():
    r = 9; big = 0
    for _ in range(12):
        L, W, N = 4, 3, int(rng.integers(3, 7)); n = 12; idx = lambda x, y: (x % L) * W + y % W; t = np.zeros((n, n)); fl = np.zeros((n, n))
        for x in range(L):
            for y in range(W):
                for u, v in ((idx(x + 1, y), idx(x, y)), (idx(x, y + 1), idx(x, y))): t[u, v] = t[v, u] = 1
        for y in range(W):
            for x, f in ((0, .5), (1, 1.), (2, .5)): fl[idx(x + 1, y), idx(x, y)] = f / W                       # flow from the cell x=0,1 to the cell x=2,3
        H = -hop_matrix(n, N, t); dg = occ(n, N) @ rng.normal(0, .5, n); H = H + np.diag(dg); w, v = np.linalg.eigh(H); psi = v[:, 0]
        c, cp = [idx(x, y) for x in (2, 3) for y in range(W)], [idx(x, y) for x in (0, 1) for y in range(W)]; y_ = np.zeros((n, n)); y_[np.ix_(c, cp)] = 1 / 36
        Y = hop_matrix(n, N, y_); D = Y - Y.T; Jm = hop_matrix(n, N, fl); Jw = Jm - Jm.T                           # both without the factor i
        a, b = D @ psi, Jw @ psi; e = float(a @ (H @ a) - w[0] * a @ a); k = float(psi @ (hop_matrix(n, N, fl ** 2 + (fl ** 2).T) @ psi))
        r = min(r, e * k / 2 - (a @ b) ** 2); big = max(big, (a @ b) ** 2 / (e * k / 2))
    report("current through the bonds between two cells (no tail)", r > -1e-12, f"smallest margin {r:.3e}, largest quotient {big:.3f}")

quick = "quick" in sys.argv[1:]
part_phases(10 if quick else 60); one_scale(10 if quick else 40); part_modes(quick); part_electrons(8 if quick else 24); part_energy(); part_current()
print("RESULT test_a " + ("OK, violations 0" if bad == 0 else f"FAILED, {bad} violations")); sys.exit(1 if bad else 0)
