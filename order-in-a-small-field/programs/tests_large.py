# Written separately from tests_small.py: configurations as bit patterns, sparse matrices, up to 12 sites. Floating point, no part of the proof.
# Lemma 4.1 (norm of the connected 2x2 matrix of (R,Z) at two sites <= <Y_xY_y>) and the block inequalities of Corollary 4.2. Controls: D < -1.
import itertools
import numpy as np
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh
rng = np.random.default_rng(77)
def ground(n, b, D, mu, lam):
    N = 1 << n; c = np.arange(N); s = np.array([2*((c >> x) & 1)-1 for x in range(n)])
    diag = sum(.5*d*s[x]*s[y] for (x, y), d in zip(b, D))-sum(.5*mu[x]*s[x] for x in range(n)); r = []; q = []; v = []
    for x, y in b: k = c[s[x] != s[y]]; r.append(k ^ ((1 << x) | (1 << y))); q.append(k); v.append(-np.ones(len(k)))
    for x in range(n): r.append(c ^ (1 << x)); q.append(c); v.append(-lam[x]*np.ones(N))
    H = (diags(diag)+coo_matrix((np.concatenate(v), (np.concatenate(r), np.concatenate(q))), shape=(N, N))).tocsr()
    p = np.linalg.eigh(H.toarray())[1][:, 0] if n <= 7 else eigsh(H, k=1, which='SA', tol=1e-13, v0=np.ones(N))[1][:, 0]
    return np.abs(p), s, c
def corr(n, b, D, mu, lam):
    p, s, c = ground(n, b, D, mu, lam); fl = [p[c ^ (1 << x)] for x in range(n)]; m = np.array([p@f for f in fl]); z = np.array([p@(t*p) for t in s])
    RR = np.array([[f@g for g in fl] for f in fl]); ZZ = np.array([[p@(t*u*p) for u in s] for t in s]); RZ = np.array([[(u*p)@f for u in s] for f in fl])
    YY = np.array([[1. if x == y else p@(-(s[x]*s[y])*p[c ^ (1 << x) ^ (1 << y)]) for y in range(n)] for x in range(n)])
    return m, z, RR, ZZ, RZ, YY
def margin(n, b, D, mu, lam):
    m, z, RR, ZZ, RZ, YY = corr(n, b, D, mu, lam); w = 9.
    for x in range(n):
        for y in range(x):
            K = [[RR[x, y]-m[x]*m[y], RZ[x, y]-m[x]*z[y]], [RZ[y, x]-m[y]*z[x], ZZ[x, y]-z[x]*z[y]]]; w = min(w, YY[x, y]-np.linalg.norm(K, 2))
    return w
def blocks(n, b, sub, stag, D, mu, lam):                 # uniform field: (4.1), (4.2) for the set 'sub' with signs 'stag'
    m, z, RR, ZZ, RZ, YY = corr(n, b, [D]*len(b), [mu]*n, [lam]*n); i = np.ix_(sub, sub); e = np.array([stag[x] for x in sub]); k = len(sub)
    T = YY[i].sum()/k**2; Z1 = (e@ZZ[i]@e)/k**2; Z0 = ZZ[i].sum()/k**2; R = RR[i].sum()/k**2
    return min(T+(z[0]*e.sum()/k)**2-Z1, z[0]**2+T-Z0, m[0]**2-(R+T+Z0-z[0]**2-3*T))
def torus(d):
    s = list(itertools.product(*map(range, d))); ix = {a: i for i, a in enumerate(s)}
    b = sorted({tuple(sorted((ix[a], ix[tuple((a[i]+(i == j)) % d[i] for i in range(len(d)))]))) for a in s for j in range(len(d)) if d[j] > 1})
    return len(s), b, [(-1)**sum(a) for a in s]
bad = 0; w = 9.
for k in range(260):
    n = int(rng.integers(2, 9)); b = [e for e in itertools.combinations(range(n), 2) if rng.random() < .5] or [(0, 1)]; kind = int(rng.integers(3))
    D = rng.uniform(-1, 1, len(b)) if kind == 0 else np.full(len(b), 1. if kind == 1 else -1.); w = min(w, margin(n, b, D, rng.uniform(-4, 4, n), 10**rng.uniform(-2.5, .5, n)))
print('Lemma 4.1, 260 random graphs with 2 to 8 sites: smallest margin %.1e' % w); bad += w < -1e-9; w = v = 9.
for d in [(12,), (4, 3), (3, 2, 2), (11,)]:
    n, b, st = torus(d)
    for D in (-1., -.6, .4, 1.):
        for mu, lam in ((.3, .02), (2., .1), (0, .05)):
            w = min(w, margin(n, b, [D]*len(b), [mu]*n, [lam]*n)); v = min(v, blocks(n, b, list(range(n))[:6], st, D, mu, lam))
print('Lemma 4.1, tori with 11 and 12 sites: smallest margin %.1e' % w); print('Corollary 4.2, sets of 6 sites: smallest margin %.1e' % v); bad += min(w, v) < -1e-8
n, b, st = torus((3, 2)); c = [min(margin(n, b, [D]*len(b), [mu]*n, [.05]*n) for mu in (0, .5, 1.5)) for D in (-1.5, -1.2, 1.6)]
print('controls: D = -1.5: %.2f, D = -1.2: %.2f (both must be negative); D = 1.6: %.4f (no violation seen, no proof)' % tuple(c)); bad += c[0] > -.1 or c[1] > -.1
print('RESULT PASS' if not bad else 'RESULT BAD')
