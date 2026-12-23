"""Part 9. Sums over polymers for local terms B that are NOT translation invariant (Lemma 4.1 and the estimates that use it).
Chain of five sites, states 0,+,-, h = |q|, r0 = 2. Insertions act on {j,j+1}, {j,j+2} and {j,j+1,j+2}; every position has its own
random operators (neutral, one entry per column) and its own strengths, some positions have none.
The sum over ALL polymers (any number of insertions, connected in space-time) is exact: the state (path value, partition of the
occupied sites into connected parts) runs through a finite set, and the sums over the histories before and after a given moment
solve two linear systems. <<G>>_X is the sum of G over the polymers that contain the insertion X at time 0. Checked for every X and x:
  (a) <<exp(c T + kappa N)>>_X          <=  (4 e^kappa)^|X| b(X)                               (Lemma 4.1)
  (b) polymers that occupy (x,0)        <=  sum over X containing x of <<T>>_X
  (c) sum of int |(w*q)(x,t)| dt        <=  sum over X, y in X and e in pi(y,X) of |grad_e w(x-.)| <<Q>>_X,   w = |x|^(-1/2), w(0) = 2
  (d) sum of (int |<u,q(t)>| dt)^2      <=  r0 sum over X, y in X and e in pi(y,X) of |grad_e u|^2 <<N Q^2>>_X,   u constant in time
In (c) and (d) the sums run over the polymers that contain a given moment of time, per unit time, and both sides are computed; these are the two places
where a sum over translates was used. b(X) is the largest strength over all translates of X, as in the paper. Couplings:
  1 as in the Lemma (mu = 0.2, kappa = 2);  2 stronger, with (e^kappa (1+Y/(1-c))^2)^|X| b(X) in (a), Y the fixed point of the proof,
  at 0.95 of the value where the fixed point disappears;  3 at 0.9 of the value where the exact sums diverge (kappa = 0; only b, c, d).
Option --control: the sums at a fixed X are replaced by their average over a chain of 200 sites that carries the same B (a density per
site, which is what translation invariance would allow); the inequalities must then fail."""
import sys, math, itertools
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import splu
control = "--control" in sys.argv
Q = (0, 1, -1); n = 5; R0 = 2
SHAPES = ((0, 1), (0, 2), (0, 1, 2))

def operators(rng, k):                               # random neutral map of the k-site states: at most one entry in each column
    st = [s for s in itertools.product(Q, repeat=k)]; out = {}
    for s in st:
        t = [r for r in st if sum(r) == sum(s) and r != s]
        if t and rng.random() < .8: out[s] = t[rng.integers(len(t))]
    return out
def model(rng, single):                              # list of (sites, map, strength); b[shape] = largest total strength over the translates
    ops, b = [], dict.fromkeys(SHAPES, 0.0)
    for sh in SHAPES:
        for j in range(n - sh[-1]):
            if single and (sh != (0, 1) or j != 0): continue
            tot = 0.0
            for _ in range(2 if single else rng.integers(0, 4)):
                m = operators(rng, len(sh)); r = 1.0 if single else rng.random()
                if single: m = {(0, 0): (1, -1), (1, -1): (0, 0)}
                ops.append((tuple(j + c for c in sh), m, r)); tot += r
            b[sh] = max(b[sh], tot)
    return ops, b
def step(state, X, m):                               # returns the new state, or None if the operator vanishes or the polymer is cut
    q, lab = list(state[0]), list(state[1]); s = tuple(q[x] for x in X)
    if s not in m: return None
    hit = {lab[x] for x in X if q[x]}; new = max(lab) + 1
    lab = [new if (l in hit and l) else l for l in lab]
    for x, v in zip(X, m[s]): q[x] = v; lab[x] = new if v else 0
    if new not in lab and any(lab): return None      # a part has died while others are alive: not connected
    ren = {0: 0}; lab = [ren.setdefault(l, len(ren)) for l in lab]
    return tuple(q), tuple(lab)
class Chain:
    def __init__(s, ops):
        vac = ((0,) * n, (0,) * n); s.idx = {vac: 0}; queue = [vac]; s.tr = []
        while queue:
            a = queue.pop()
            for o, (X, m, r) in enumerate(ops):
                b = step(a, X, m)
                if b is None or (a == vac and b == vac): continue
                if b not in s.idx: s.idx[b] = len(s.idx); queue.append(b)
                s.tr.append((s.idx[a], s.idx[b], o))
        s.q = np.array([st[0] for st in s.idx]); s.h = np.abs(s.q).sum(1).astype(float); s.ops = ops; s.N = len(s.idx)
        s.i, s.j, s.o = np.array(s.tr).T
    def finite(s, scale, a):                         # do the sums converge? spectral radius of D K below one
        w = np.array([scale * r for _, _, r in s.ops])[s.o]; keep = (s.i > 0) & (s.j > 0)
        K = np.zeros((s.N, s.N)); np.add.at(K, (s.i[keep], s.j[keep]), w[keep]); K[1:] /= a * s.h[1:, None]
        return max(abs(np.linalg.eigvals(K))) < 1
    def solve(s, scale, kappa, rate):                # rate = decay rate of each path value; returns before/after sums
        w = np.array([scale * r * math.exp(kappa * len(X)) for X, m, r in s.ops])[s.o]; D = np.zeros(s.N); D[1:] = 1 / rate[1:]
        T = sp.csc_matrix((w, (s.i, s.j)), shape=(s.N, s.N)); T1 = T.copy().tolil(); src = np.asarray(T[0].todense()).ravel().copy(); end = np.asarray(T[:, 0].todense()).ravel().copy()
        T1[0, :] = 0; T1[:, 0] = 0; K = sp.csc_matrix(T1); I = sp.identity(s.N, format="csc"); src[0] = 0; end[0] = 0
        f = splu((I - (sp.diags(D) @ K).T).tocsc()).solve(src)      # f = src + (D K)^T f : weight of all histories that enter a state
        g = splu((I - sp.diags(D) @ K).tocsc()).solve(D * end)      # g = D (end + K g)   : weight of all continuations, holding time included
        assert f.min() > -1e-12 and g.min() > -1e-12
        fh = D * f; fh[0] = 1.0; gg = g.copy(); gg[0] = 1.0
        s.total = float(src @ g); s.f, s.g, s.D = f, g, D
        cnt = np.bincount(s.o, weights=fh[s.i] * w * gg[s.j], minlength=len(s.ops)); return cnt
def fixed(b, scale, kappa, a):                       # smallest solution of the fixed point equation, or None
    y = 0.0
    for _ in range(20000):
        z = sum(len(sh) * scale * v * math.exp(kappa * len(sh)) * (1 + y / a) ** (2 * len(sh)) for sh, v in b.items())
        if z > 1e6: return None
        if abs(z - y) < 1e-14: return z
        y = z
    return None
w0 = 2.0; wpot = lambda r: w0 if r == 0 else abs(r) ** -.5
def path(X): return [e for lo, hi in zip(X, X[1:]) for e in range(lo, hi)]        # all edges pi(y,X), y in X; e stands for (e,e+1)
def run(seed, single, regime):
    rng = np.random.default_rng(seed); ops, b = model(rng, single); ch = Chain(ops); kappa, c = 2.0, .6; a = 1 - c
    base = sum(len(sh) * v * (4 * math.exp(kappa)) ** len(sh) for sh, v in b.items()); scale = .2 / base; fac = lambda k: (4 * math.exp(kappa)) ** k
    def bisect(good):
        lo, hi = 0.0, 1.0
        while good(hi) and hi < 4: hi *= 2
        for _ in range(45): mid = (lo + hi) / 2; lo, hi = (mid, hi) if good(mid) else (lo, mid)
        return lo
    if regime == 2: scale = .95 * bisect(lambda z: fixed(b, z, kappa, a) is not None); y = fixed(b, scale, kappa, a); fac = lambda k: (math.exp(kappa) * (1 + y / a) ** 2) ** k
    if regime == 3: kappa = 0.0; scale = .9 * bisect(lambda z: ch.finite(z, a))
    sets = sorted({X for X, _, _ in ops})
    def at(k, r, extra=0.0):
        cnt = ch.solve(scale, k, r * ch.h - extra); return np.array([sum(v for v, (Y, _, _) in zip(cnt, ops) if Y == X) for X in sets])
    loc = lambda v: np.full(len(sets), v.sum() / 200) if control else v               # the control: density per site instead of the local sum
    d = .01 * a; k = .01; R = {(i, j): at(kappa + i * k, a + j * d) for i in (-1, 1) for j in (-1, 0, 1)}
    NQ2 = loc(sum(i * (R[i, -1] - 2 * R[i, 0] + R[i, 1]) for i in (-1, 1)) / (2 * k * d * d)); T = loc((at(kappa, a - d / 10) - at(kappa, a + d / 10)) / (.2 * d))
    rho = at(kappa, a); wt = ch.f * ch.g * ch.D; q = ch.q; here = np.array([sum(v for v, X in zip(rho, sets) if x in X) for x in range(n)])
    ra = max(rho[i] / (loc(rho)[i] if control else fac(len(X)) * scale * b[tuple(x - X[0] for x in X)]) for i, X in enumerate(sets)) if regime < 3 else 0.0
    rb = max(wt[q[:, x] != 0].sum() / max(1e-300, sum(v for v, X in zip(T, sets) if x in X)) for x in range(n) if here[x] > 0)
    rc = max(float(wt @ np.abs(q @ np.array([wpot(x - z) for z in range(n)]))) / float(sum(v * sum(abs(wpot(x - e) - wpot(x - e - 1)) for e in path(X)) for v, X in zip(T, sets))) for x in range(-3, n + 3))
    rd = 0.0; rng2 = np.random.default_rng(99); at(kappa, a); free = ch.total
    for t in range(12):
        u = rng2.normal(size=n) if t > 3 else (np.arange(n) > t).astype(float); A = np.abs(q @ u); tot = []
        if A.max() == 0: continue
        z = .01 * a / A.max()
        for sg in (-1, 1): at(kappa, a, sg * z * A); tot.append(ch.total)
        rhs = R0 * sum(v * sum((u[e + 1] - u[e]) ** 2 for e in path(X)) for v, X in zip(NQ2, sets))
        if rhs > 0: rd = max(rd, (tot[0] - 2 * free + tot[1]) / z ** 2 / rhs)
    return ch.N, ra, rb, rc, rd, here.min(), here.max()
ok = True
for regime in (1, 2, 3):
    print(f"couplings {regime}")
    for seed, single in ((1, False), (2, False), (3, False), (4, True)):
        N, ra, rb, rc, rd, lo, hi = run(seed, single, regime); good = max(ra, rb, rc, rd) <= 1 + 1e-6; ok &= good
        print(f"  {'single bond' if single else 'random B, ' + str(seed)}: {N} states; incidences per unit time at a site from {lo:.2e} to {hi:.2e}; left/right side: "
              + (f"(a) {ra:.4f} " if regime < 3 else "") + f"(b) {rb:.4f} (c) {rc:.4f} (d) {rd:.4f}  {good}", flush=True)
print("RESULT part9", "PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
