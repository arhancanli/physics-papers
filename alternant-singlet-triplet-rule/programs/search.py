# Search for S1 < T1 with all neutral eigenvalues of V in [r, 1]: half-filled, h + h atoms, any real hopping between the halves. Also: unequal site energies with on-site repulsion.
import numpy as np, sys, time
from scipy.optimize import minimize
from ed import *
h, seed, limit = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]); n = 2*h; rng = np.random.default_rng(seed); T0 = time.time()
S = states(n, h); N = len(S); I = np.eye(N); iu = np.triu_indices(N); Pm = np.zeros((N*N, len(iu[0])))
Pm[iu[0]*N+iu[1], range(len(iu[0]))] += np.where(iu[0] == iu[1], 1, .5**.5); k = iu[0] != iu[1]; Pm[(iu[1]*N+iu[0])[k], np.arange(len(iu[0]))[k]] += .5**.5
from scipy.sparse import csr_matrix, kron, identity
Ps = csr_matrix(Pm); del Pm; bonds = [(x, y) for x in range(h) for y in range(h, n)]; HS, HT = [], []
for x, y in bonds:
    t = np.zeros((n, n)); t[x, y] = t[y, x] = 1; K = hopping(t, h); HS.append((Ps.T @ (kron(K, identity(N)) + kron(identity(N), K)) @ Ps).toarray()); A, B = hopping(t, h+1), hopping(t, h-1); HT.append((kron(A, identity(B.shape[0])) + kron(identity(A.shape[0]), B)).toarray())
HS, HT = np.array(HS), np.array(HT); q0 = (occupation(n, h)[:, None]+occupation(n, h)[None]-1).reshape(-1, n)[iu[0]*N+iu[1]]; q1 = (occupation(n, h+1)[:, None]+occupation(n, h-1)[None]-1).reshape(-1, n)
C = np.linalg.svd(np.eye(n)-1/n)[0][:, :n-1]
def levels(t, W, e):
    a = np.tensordot(t, HS, 1); b = np.tensordot(t, HT, 1); a[np.diag_indices(len(a))] += .5*np.einsum('ix,xy,iy->i', q0, W, q0) + q0@e; b[np.diag_indices(len(b))] += .5*np.einsum('ix,xy,iy->i', q1, W, q1) + q1@e
    s = np.linalg.eigvalsh(a)[:2]; return s[1]-np.linalg.eigvalsh(b)[0], s[0]
def unpack(p, r):
    t = p[:h*h]; M = p[h*h:h*h+(n-1)**2].reshape(n-1, n-1); Q = np.linalg.qr(M)[0]; w = r+(1-r)*np.sin(p[h*h+(n-1)**2:])**2; w = w if w.max() <= r else r+(1-r)*(w-r)/max(w.max()-r, 1e-9); return t, C@Q@np.diag(w)@Q.T@C.T
def start(r, j):
    if h == 2 and j == 0: M = np.eye(3); u = C.T@np.array([1, 1, -1, -1.])/2; M[:, 0] = u; return np.r_[np.full(4, .36), M.ravel(), 0, np.pi/2, np.pi/2]
    return np.r_[rng.normal(size=h*h)*np.exp(rng.normal()-1)*(rng.random(h*h) < .8), rng.normal(size=(n-1)**2), rng.choice([.1, 1.4], n-1)]
for r in [float(x) for x in sys.argv[4:]]:
    best = (9, None); j = 0; t1 = time.time()
    while time.time()-t1 < limit:
        o = minimize(lambda p: levels(*unpack(p, r), np.zeros(n))[0], start(r, j), method='Powell' if j % 2 else 'Nelder-Mead', options=dict(maxfev=3000 if h == 2 else 500, xatol=1e-7, fatol=1e-10) if not j % 2 else dict(maxfev=3000 if h == 2 else 700)); j += 1
        if o.fun < best[0]: best = (o.fun, o.x)
    t, W = unpack(best[1], r); print('%d atoms, r = %.3f: starts %3d, smallest S1 - T1 = %+.2e (largest eigenvalue 1)  hopping %s' % (n, r, j, best[0], np.round(t, 3)), flush=True)
if h == 2:
    best = (9, None)
    for j in range(60):
        o = minimize(lambda p: levels(p[:4], np.eye(4), p[4:])[0], np.r_[rng.normal(size=4)*.3, rng.normal(size=4)*.7], method='Nelder-Mead', options=dict(maxfev=3000)); best = min(best, (o.fun, tuple(np.round(o.x, 3))))
    print('control: on-site repulsion 1, site energies free: smallest S1 - T1 = %.4f' % best[0], best[1])
print(peak())
