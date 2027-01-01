"""near.py states SHOTS SEED [NAMES] | near.py noise SHOTS SEED P2 PM PR [DRIFT common|each]: 24 sites, density .1. The two states nearest to passing, and two further signals.
RH: single holes without empty neighbours at mixed positions, coverings of the other sites RESONATE, each pair is emptied coherently with weight p = .04.
S: two separate coherent pieces, the star of a random hexagon (12 sites) and the other 12 sites; inside a piece the state is like R, no bond and no coherence between the pieces.
T (setting T: n, d along X, s along Z, no further CNOT): minus the mean over the bonds of kappa q_x q_z, q = 0 where the spin reads 1: a single hole moves over a bond.
W2: like W, for the 24 pairs of neighbouring hexagons. DRIFT: rms phase per layer of every qubit, slow (fixed during a run), the same for all qubits or independent."""
import os, sys, time; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shots import *
def loops(T):
    """two hexagons with one common site, joined: ten sites"""
    h = [frozenset(x) for x in T.hexa]; return [tuple(h[i] ^ h[j]) for i in range(len(h)) for j in range(i) if len(h[i] & h[j]) == 1]
def evalT(T, q, s, t):
    """single-hole signal; q, t = readings (+1, -1) of n and of the corrected labels, s = spin readings (0, 1); arrays (N, shots)"""
    q = q * (s == 0); return -np.mean([q[x] * q[z] * (t[x] * t[z] if k else 1.) for x, z, k in (T.bonds[i] for i in T.valid)], 0)
class Near(Lab):
    def __init__(s, rng):
        super().__init__(24, .1, rng); T = s.T; N = s.N; s.hx = [frozenset(h) for h in T.hexa]
        s.loops = loops(T); assert len(s.loops) == 24
        s.star = []
        for h in s.hx:
            S = set(h)
            for k, t in T.tri:
                if len(set(t) & h) == 2: S |= set(t)
            assert len(S) == 12; s.star.append(np.array([x in S for x in range(N)]))
        s.wS = weights(T, .2033); s.PS = Paths(T, .2033); s.pool = {i: [] for i in range(8)}; s.wK = weights(T, .19); s.PK = Paths(T, .19); s.kp = []; s.r = .04 / .96
    # ---- members: (n, s) and a function that restricts or changes the list of packings of state R with the weights w
    def cut(s, h, K):
        ok = np.ones(len(K), bool)
        for x, z, k in s.T.bonds:
            if s.star[h][x] != s.star[h][z]:
                L = K >> U(s.N) if k else (K ^ (K >> U(s.N))) & U((1 << s.N) - 1); ok &= ~(((L >> U(x)) & (L >> U(z)) & U(1)) == 1)
        return ok
    def memberS(s):
        h = int(s.rng.integers(8))
        while not s.pool[h]:
            s.PS.noise(20000, s.rng); B = s.PS.draw(s.rng); K = np.zeros(20000, U)
            for x in range(2 * s.N): K |= B[x].astype(U) << U(x)
            for g in range(8):
                j = np.flatnonzero(s.cut(g, K)); s.pool[g] += [(B[:s.N, i].copy(), B[2 * s.N:3 * s.N, i].copy()) for i in j[:400]]
        n, sp = s.pool[h].pop(); return n, sp, s.wS, lambda K, A: (lambda m: (K[m], A[m]))(s.cut(h, K))
    def memberRH(s):
        N = s.N; T = s.T
        while not s.kp:
            s.PK.noise(4000, s.rng); B = s.PK.draw(s.rng); e = B[:N] == 0; bad = sum((e[x] & e[z]) * 1 for x, z, k in T.bonds) > 0; s.kp += [B[:N, j].copy() for j in np.flatnonzero(~bad)[:300]]
        n0 = s.kp.pop(); R = s.wK[:, :2] / s.wK[:, 2:]; occ = sum(1 << x for x in range(N) if n0[x]); memo = {0: 1.}
        bd = [((1 << x) | (1 << z), R[x, k] * R[z, k] * math.sqrt(s.r)) for i, (x, z, k) in enumerate(T.bonds) if i in T.valid]; un = [(1 << x, R[x, 0]) for x in T.up[0]]
        def comp(m):       # weight of all ways to fill the emptied sites m with pairs
            if m not in memo: lo = m & -m; memo[m] = sum(a * comp(m ^ b) for b, a in bd if b & lo and b & m == b)
            return memo[m]
        def change(K, A):
            m = (K & U((1 << N) - 1)) ^ U(occ); ok = (K & U((1 << N) - 1) & ~U(occ)) == 0; K = K[ok]; A = A[ok]; m = m[ok]; q, i = np.unique(m, return_inverse=True); c = np.array([comp(int(v)) if bin(int(v)).count("1") <= 8 else 0. for v in q]); A = A * c[i]; ok = A != 0; return K[ok], A[ok]
        res = []           # all packings with these holes, pairs emptied
        def go(x, used, ps):
            while x < N and used >> x & 1: x += 1
            if x == N: res.append(ps); return
            if x in T.up[0]: go(x + 1, used | 1 << x, ps + [(1 << x, 0, R[x, 0], (x,))])
            for i in T.valid:
                a, b, k = T.bonds[i]
                if x in (a, b) and not (used >> a | used >> b) & 1: go(x, used | 1 << a | 1 << b, ps + [((1 << a) | (1 << b), k, R[a, k] * R[b, k], (a, b))])
        go(0, ((1 << N) - 1) & ~occ, []); tab = {}
        for ps in res:
            a0 = math.prod(v[2] for v in ps); two = [v for v in ps if len(v[3]) == 2]
            for c in range(4):
                for rem in itertools.combinations(two, c):
                    left = tuple(sorted(v[3] for v in ps if v not in rem)); tab[left] = tab.get(left, 0.) + a0 * s.r ** (c / 2)
        key = list(tab); q = np.cumsum([tab[v] ** 2 for v in key]); D = key[min(len(key) - 1, int(np.searchsorted(q, s.rng.random() * q[-1])))]; n = np.zeros(N, np.uint8); sp = n.copy()
        for v in D:
            n[list(v)] = 1
            if len(v) == 2: sp[v[s.rng.integers(2)]] = 1
        return n, sp, s.wK, change
    def memberR(s):
        if not getattr(s, "rp", []): no, sp, d = s.config(2000); s.rp = [(no[:, j], sp[:, j]) for j in range(2000)]
        return *s.rp.pop(), s.w, lambda K, A: (K, A)
    def readT(s, name, n):
        """n readings in setting T: results of n, spin readings, corrected labels"""
        N = s.N; q = np.zeros((N, n)); t = q.copy(); a = np.zeros((N, n), int)
        for j in range(n): _, a[:, j], w, f = getattr(s, "member" + name)(); x = xread(*f(*patterns(s.T, w, a[:, j], np.ones(N, bool), a[:, j] == 1)), 2 * N, s.rng); q[:, j] = x[:N]; t[:, j] = x[N:]
        return q, a, t
    def run(s, name, n):
        N = s.N; T = s.T; mem = getattr(s, "member" + name); one = np.ones(N, bool); res = {}; t0 = time.time()
        no = np.zeros((N, n), np.uint8); sp = no.copy(); t = np.zeros((N, n))
        for j in range(n):
            no[:, j], sp[:, j], w, f = mem(); K, A = f(*patterns(T, w, sp[:, j], no[:, j], no[:, j])); K = K >> U(N); o = np.argsort(K); t[:, j] = xread(K[o], A[o], N, s.rng)
        r = s.evalZ(no, sp, t); res.update({"E": r["empty"], "M": r["far"], "W": r["six"], "density": r["holes"] / N}); g = gweights(T, s.w, no, sp, s.loops); res["W2"] = (g * np.array([t[list(h)].prod(0) for h in s.loops])).sum(0); res["sum g2^2"] = (g ** 2).sum(0)
        res["T"] = evalT(T, *s.readT(name, n)); Q = []
        for role in range(3):       # setting Q, phase 0
            m = n // 3; r2 = np.array([x % 3 != role for x in range(N)]); q = np.zeros((N, m)); s2 = np.zeros((N, m), int); d = q.copy()
            for j in range(m):
                c, a, w, f = mem(); s2[:, j] = np.where(r2, a ^ c, a); K, A = f(*patterns(T, w, np.where(r2, 1 - s2[:, j], s2[:, j]), one, s2[:, j] == 1)); x = xread(K, A, 2 * N, s.rng); q[:, j] = x[:N]; d[:, j] = x[N:]
            Q.append(s.evalQ(role, q, s2, d))
        for a, b in (("A", "A"), ("A_u", "up"), ("A_d", "down")): res[a] = np.concatenate([v[b] for v in Q])
        print(f"{name}: " + "  ".join(f"{k} {v.mean():.4f}+-{v.std() / len(v) ** .5:.4f} [{v.std():.3f}]" for k, v in res.items()) + f"  s {time.time() - t0:.0f} MB {peak():.0f}", flush=True); return {k: (v.mean(), v.std(), len(v)) for k, v in res.items()}
def noise(n, seed, p2, pm, pr, drift=0., kind="common"):
    rng = np.random.default_rng(seed); L = Near(rng); T = L.T; N = T.N; t0 = time.time(); one = np.ones(n, np.uint8); out = {}
    eta = lambda m: None if not drift else np.broadcast_to(rng.normal(0, drift, (1, m)), (4 * N, m)) if kind == "common" else rng.normal(0, drift, (4 * N, m))
    v = []; kk = None
    for r in range(3): P = Paths(T, L.y, r); P.noise(n // 3, rng, p2, pm, pr, eta(n // 3)); B = P.draw(rng); q, kk, _ = P.pairs(B, P.amp(B)); v.append(q)
    out["A"] = np.concatenate([q.mean(0) for q in v]); out["A_d"] = np.concatenate([q[kk == 1].mean(0) for q in v]); P = Paths(T, L.y); P.noise(n, rng, p2, pm, pr, eta(n)); B = P.draw(rng); A = P.amp(B); no, d, s = (B[q * N:q * N + N] for q in range(3)); h = 0.
    for i in T.valid:
        x, z, k = T.bonds[i]; h = h - P.ratio(B, A, [(x, one), (z, one)] + ([(N + x, one), (N + z, one)] if k else []), (s[x] == 0) & (s[z] == 0)) / len(T.valid)
    out["T"] = h
    for nm, LL in (("W", T.hexa), ("W2", L.loops)):
        g = gweights(T, L.w, no, s, LL); out[nm] = sum(g[i] * P.ratio(B, A, [(N + x, one) for x in q] + [(3 * N + x, s[x]) for x in q], g[i] != 0) for i, q in enumerate(LL)); out["sum g^2 " + nm] = (g ** 2).sum(0)
    out["E"] = sum((no[x] | no[z]) == 0 for x, z, k in T.bonds) * 1.; out["density"] = 1 - no.mean(0)
    print(f"noise p2 {p2} pm {pm} pr {pr} drift {drift} {kind if drift else ''}: " + "  ".join(f"{k} {a.mean():.4f}+-{a.std() / len(a) ** .5:.4f}" for k, a in out.items()) + f"  s {time.time() - t0:.0f} MB {peak():.0f}", flush=True)
if __name__ == "__main__":
    a = sys.argv; n = int(a[2]); seed = int(a[3])
    if a[1] == "noise": noise(n, seed, *(float(x) for x in a[4:7]), float(a[7]) if len(a) > 7 else 0., a[8] if len(a) > 8 else "common")
    else:
        L = Near(np.random.default_rng(seed)); r = {k: L.run(k, n) for k in (a[4:] or ("R", "RH", "S"))}
        if len(r) < 3: sys.exit()
        for s, k, v in (("RH", "T", 0.), ("S", "W2", 0.)): m, sd, c = r[s][k]; assert abs(m - v) < 5 * sd / c ** .5 + 1e-12, (s, k, m)      # must vanish
        for s, k in (("R", "T"), ("RH", "W"), ("S", "T")): m, sd, c = r[s][k]; assert m > 4 * sd / c ** .5, (s, k, m, sd)                  # must not vanish
        print("near.py: passed")
