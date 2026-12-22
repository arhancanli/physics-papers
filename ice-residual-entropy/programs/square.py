"""Both inequalities on square ice, where the answer is known: W = (4/3)^(3/2) (Lieb 1967). Small sizes, double precision."""
import math, sys
import numpy as np
W = (4/3)**1.5; bad = 0; print(f'exact value {W:.6f}')
def lam(m):
    """m neighbouring columns of the square lattice, bonds to other columns loose; growth of the number of configurations per layer"""
    T = np.zeros((2**m, 2**m))
    for a in range(2**m):
        cur = {(0, h): 1 for h in (0, 1)}
        for i in range(m):
            nx = {}
            for (b, h), w in cur.items():
                for v in (0, 1):
                    h2 = 2-h-v-(a >> i & 1)          # arrows with n = 1 at the site: left, right, down, up
                    if h2 in (0, 1): nx[(b | v << i, h2)] = nx.get((b | v << i, h2), 0)+w
            cur = nx
        for (b, _), w in cur.items(): T[b, a] += w
    x = np.ones(2**m)
    for _ in range(200): y = T@x; r = y/x; x = y/y.max()
    return r.min(), r.max()
L = [lam(m) for m in range(1, 10)]; last = 0
for m in range(1, 9):
    v = L[m][0]/L[m-1][1]; bad += not last < v < W; last = v; print(f'lower bound, {m} columns: {math.floor(v*1e6)/1e6:.6f}')
def cylinder(p, q):
    """square lattice modulo (q,-p): oxygen n is joined to n+p and n+q; one gate per oxygen"""
    N = p+q; K = N//2; ix = {e: i for i, e in enumerate([('p', i) for i in range(-p, 0)]+[('q', i) for i in range(-q, 0)])}
    st = [s for s in range(1 << N) if bin(s).count('1') == K]; pos = {s: i for i, s in enumerate(st)}; I = []; O = []
    for s in st:
        rest = sum(1 << ix[t, i-1] for (t, i), b in ix.items() if s >> b & 1 and i != -(p if t == 'p' else q))
        a, b = s >> ix['p', -p] & 1, s >> ix['q', -q] & 1; P, Q = 1 << ix['p', -1], 1 << ix['q', -1]
        for u in ([rest | P | Q] if a and b else [rest] if not (a or b) else [rest | P, rest | Q]): I.append(pos[s]); O.append(pos[u])
    step = lambda x: np.bincount(O, weights=x[I], minlength=len(st)); x = np.ones(len(st))
    for _ in range(600): x = step(x); x /= x.max()
    z = x.copy()
    for _ in range(4*N): z = step(z)
    return N, (z/x).max()**(1/(4*N))
for p, q in ((1, 4), (2, 5), (3, 5), (3, 8), (5, 8), (4, 11)):
    N, v = cylinder(p, q); bad += v < W; print(f'upper bound, cylinder ({p},{q}), N={N}: {math.ceil(v*1e6)/1e6:.6f}')
print('RESULT square ice: every bound lies on the right side of the exact value' if not bad else 'FAILED'); sys.exit(int(bool(bad)))
