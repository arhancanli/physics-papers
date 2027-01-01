"""Section 5: electrons and holes on a ring of 6 sites, attraction with non-negative Fourier weights."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bilayer import *
L = 6; rng = np.random.default_rng(3); bad = 0; cache = {}
def lay(N):
    if N not in cache:
        st = np.array(sorted(sum(1 << i for i in s) for s in combinations(range(L), N)), dtype=np.int64)
        cache[N] = (st, ((st[:, None] >> np.arange(L)) & 1).astype(float))
    return cache[N]
def one(N, m, phi, U, W):                                                  # a charge that sees the flux phi, mass m
    st, n = lay(N); h = np.zeros((L, L), complex)
    for i in range(L): h[(i+1) % L, i] = -np.exp(1j*phi/L)/2/m; h[i, (i+1) % L] = -np.exp(-1j*phi/L)/2/m
    return one_body(st, h+np.diag(U), 0).toarray() + np.diag(0.5*np.einsum('si,ij,sj->s', n, W, n))
def E(Ne, Nh, me, mh, fe, fh, Ue, Uh, W, V):
    """the hole has the opposite charge: physical flux fh acts on it as -fh"""
    a, b = one(Ne, me, fe, Ue, W), one(Nh, mh, -fh, Uh, W); na, nb = lay(Ne)[1], lay(Nh)[1]
    H = np.kron(a, np.eye(len(b))) + np.kron(np.eye(len(a)), b) - np.diag((na @ V @ nb.T).ravel()); return la.eigvalsh(H, subset_by_index=[0, 0])[0]
k = np.arange(L); C = np.cos(2*np.pi*np.outer(k, k)/L); circ = lambda w: (C[(k[:, None]-k[None, :]) % L] @ w)/L
def trial(charged=False, sign=1):
    w = rng.exponential(size=L); w = (w+w[-k % L])*3; V = sign*circ(w); W = circ((lambda x: x+x[-k % L])(rng.normal(size=L)*3)); U = rng.normal(size=L)*(3 if charged else 1); Uh = -U if charged else U
    me, mh = 1.0, rng.uniform(.1, 1); f1, f2 = rng.uniform(0, 2*np.pi, 2); r = []
    r.append(E(3, 2, 1, 1, f1, f1, U, Uh, W, V)+E(2, 3, 1, 1, f1, f1, U, Uh, W, V)-E(3, 3, 1, 1, f1, f1, U, Uh, W, V)-E(2, 2, 1, 1, f1, f1, U, Uh, W, V))
    r.append(E(2, 2, 1, 1, f1, f2, U, Uh, W, V)+E(2, 2, 1, 1, f2, f1, U, Uh, W, V)-E(2, 2, 1, 1, f1, f1, U, Uh, W, V)-E(2, 2, 1, 1, f2, f2, U, Uh, W, V))
    z = np.zeros(L); x = E(2, 2, me, mh, 0, 0, z, z, W, V); mm = 2/(1/me+1/mh)
    r += [x-(E(2, 2, me, me, 0, 0, z, z, W, V)+E(2, 2, mh, mh, 0, 0, z, z, W, V))/2, E(2, 2, mm, mm, 0, 0, z, z, W, V)-x]; return np.array(r) < -1e-9
n = 40; a = sum(trial() for _ in range(n)); b = sum(trial(charged=True) for _ in range(n)); c = sum(trial(sign=-1) for _ in range(n))
print('violations: imbalance, flux, mass below, mass above'); print('theorem', a.tolist(), 'of', n); print('control, charged disorder', b.tolist()); print('control, repulsion between electrons and holes', c.tolist())
ok = a.sum() == 0 and b[:2].sum() > 0 and c[:3].sum() > 0; print('ALL PASSED' if ok else 'FAILED'); sys.exit(not ok)
