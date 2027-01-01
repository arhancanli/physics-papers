"""Spin-1/2 Heisenberg antiferromagnet, ground state with total spin zero.
Ratio |cov(S1.S2, S3.S4)| / sum of |<Si.Sj>| (i in {1,2}, j in {3,4}) over all disjoint pairs of sites.
Bipartite graphs with random couplings: the theorem gives at most 4.2.  Control: the ring with second
neighbours at half strength (two dimer states), where the ratio grows with the length.  Floating point."""
import itertools, sys
import numpy as np
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)

def solve(n, J):
    st = np.array([s for s in range(2**n) if bin(s).count("1") == n//2]); pos = {int(s): i for i, s in enumerate(st)}
    def ss(x, y):                                             # S_x.S_y as (diagonal, permutation): (P-1/2)/2, P = exchange
        bx, by = (st >> x) & 1, (st >> y) & 1
        t = np.where(bx != by, st ^ (1 << x) ^ (1 << y), st)
        return np.array([pos[int(a)] for a in t])
    perm = {p: ss(*p) for p in itertools.combinations(range(n), 2)}
    H = np.zeros((len(st),)*2); i = np.arange(len(st))
    for p, j in J.items(): np.add.at(H, (perm[p], i), j/2)
    e, v = np.linalg.eigh(H); g = v[:, e < e[0]+1e-9]; d = g.shape[1]
    ap = lambda p, a: (a[perm[p]] - a/2)/2
    c2 = {p: float((g*ap(p, g)).sum())/d for p in perm}
    best = (0., None)
    for p, q in itertools.combinations(perm, 2):
        if set(p) & set(q): continue
        cov = float((ap(p, g)*ap(q, g)).sum())/d - c2[p]*c2[q]
        s = sum(abs(c2[tuple(sorted((a, b)))]) for a in p for b in q)
        if abs(cov) > 1e-9: best = max(best, (abs(cov)/max(s, 1e-12), (p, q)))
    return best[0], d

worst = 0.
for it in range(60):
    n = 6 if it < 50 else 8; m = n//2
    J = {(x, m+x): rng.exponential()+.02 for x in range(m)}
    J.update({(x, m+x-1): rng.exponential()+.02 for x in range(1, m)})
    for x in range(m):
        for y in range(m, n):
            if (x, y) not in J and rng.random() < .5: J[x, y] = rng.exponential()**2
    r, d = solve(n, J); assert d == 1; worst = max(worst, r)
print(f"60 bipartite graphs, 6 and 8 sites: largest ratio {worst:.4f} (theorem: at most 4.2)")
for n in (6, 8, 10):
    J = {}
    for x in range(n):
        J[tuple(sorted((x, (x+1) % n)))] = 1.; J[tuple(sorted((x, (x+2) % n)))] = .5
    r, d = solve(n, J); print(f"control, ring of {n} with second neighbours at half strength: ground states {d}, largest ratio {r:.3g}")
print("PASS" if worst <= 4.2 else "VIOLATION"); sys.exit(0 if worst <= 4.2 else 1)
