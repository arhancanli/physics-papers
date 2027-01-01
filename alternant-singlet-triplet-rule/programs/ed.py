# Exact diagonalisation with bit strings. H = sum t_xy c*_x c_y (both spins) + sum_x e_x n_x + 1/2 sum_xy V_xy q_x q_y, q_x = n_x - 1.
import numpy as np, itertools, resource
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import eigsh, LinearOperator
def states(V, n):
    return [sum(1 << i for i in c) for c in itertools.combinations(range(V), n)]
def occupation(V, n):
    return np.array([[(b >> x) & 1 for x in range(V)] for b in states(V, n)], float).reshape(-1, V)
def hopping(t, n):
    V = len(t); S = states(V, n); pos = {b: i for i, b in enumerate(S)}; r, c, v = [], [], []
    for j, b in enumerate(S):
        for y in range(V):
            if not (b >> y) & 1: continue
            for x in range(V):
                if t[x, y] == 0 or (x != y and (b >> x) & 1): continue
                lo, hi = min(x, y), max(x, y); between = bin((b >> (lo + 1)) & ((1 << max(hi - lo - 1, 0)) - 1)).count('1') if hi > lo else 0
                r.append(pos[(b ^ (1 << y)) | (1 << x)]); c.append(j); v.append(t[x, y] * (-1) ** between)
    return coo_matrix((v, (r, c)), shape=(len(S), len(S))).tocsr()
def diagonal(W, e, nu, nd):
    V = len(W); a = occupation(V, nu) - 1; b = occupation(V, nd); q = lambda o: .5 * np.einsum('ix,xy,iy->i', o, W, o)
    return (q(a) + a @ e)[:, None] + (q(b) + b @ e)[None, :] + a @ W @ b.T + e.sum()
def dense(t, W, e, nu, nd):
    K, L = hopping(t, nu).toarray(), hopping(t, nd).toarray()
    return np.linalg.eigvalsh(np.kron(K, np.eye(len(L))) + np.kron(np.eye(len(K)), L) + np.diag(diagonal(W, e, nu, nd).ravel()))
def without(a, b, tol=1e-7):                     # levels a with the levels b removed (multiplicities kept): spin exactly S from S_z = S and S_z = S+1
    a = list(a)
    for y in b:
        i = int(np.argmin(np.abs(np.array(a) - y))); assert abs(a[i] - y) < tol; a.pop(i)
    return np.array(a)
def lowest(t, W, nu, nd, k, even=False, tol=1e-10):  # Lanczos; even=True: only matrices equal to their transpose (even total spin)
    e = np.zeros(len(t)); K = hopping(t, nu); L = K if nd == nu else hopping(t, nd); D = diagonal(W, e, nu, nd); s = D.shape; B = np.empty(s)
    def mul(w):
        w = w.reshape(s)
        if even:                                 # w symmetric: the two hopping terms are transposes of each other; in place, to save memory
            z = w; w = w + w.T; w *= .5; r = K @ w; r = r + r.T; B[:] = z; B[:] -= w; B[:] *= 1e3; r += B
        else:
            r = K @ w; r += (L @ w.T).T
        np.multiply(D, w, out=B); r += B; return r.ravel()
    n = D.size
    if n <= 500: return np.linalg.eigvalsh(np.array([mul(x) for x in np.eye(n)]))[:k]
    v = np.random.default_rng(5).normal(size=s); v = (v + v.T if nu == nd else v).ravel()
    return np.sort(eigsh(LinearOperator((n, n), matvec=mul, dtype=float), k=k, which='SA', tol=tol, v0=v, ncv=14 if n < 300000 else 8, return_eigenvectors=False))
def peak():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss; m = m / 1e6 if __import__('sys').platform == 'darwin' else m / 1e3
    if m > 280: raise SystemExit('memory above 280 MB')
    return 'peak memory %.0f MB' % m
