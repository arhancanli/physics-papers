"""Gap test on frustrated lattices: E1(N)-E(N) >= (E(N+1)+E(N-1)-2E(N))/2 if |V| <= 2t, t > 0.
Kagome torus with 12 sites, triangular torus with 12 sites, pyrochlore cube with 16 sites; t = 1.
Sparse Lanczos (scipy).  Controls V = 20 t.  Usage: python frustrated_tori_test.py.  Floating point."""
import itertools, resource
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl

def lattice(cell, L, offsets):
    "sites = cell x basis; bonds = pairs at the smallest distance on the torus"
    cell, offsets = np.array(cell, float), np.array(offsets, float); d = len(L)
    pos = np.array([np.array(c) + o for c in itertools.product(*map(range, L)) for o in offsets])
    sh = [np.array(s)*np.array(L) for s in itertools.product((-1, 0, 1), repeat=d)]
    dist = np.array([[min(np.linalg.norm((p-q+s) @ cell) for s in sh) for q in pos] for p in pos])
    m = dist[dist > 1e-9].min()
    return len(pos), [(i, j) for i in range(len(pos)) for j in range(i) if dist[i, j] < m*1.01]

def levels(n, edges, N, V, k=3):
    st = np.array([s for s in range(2**n) if bin(s).count("1") == N], dtype=np.int64); dim = len(st)
    diag = np.zeros(dim); row, col = [], []
    for x, y in edges:
        nx, ny = (st >> x) & 1, (st >> y) & 1; diag += V*nx*ny
        i = np.nonzero(nx != ny)[0]; row.append(np.searchsorted(st, st[i] ^ (1 << x) ^ (1 << y))); col.append(i)
    r, c = np.concatenate(row), np.concatenate(col)
    H = sp.csr_matrix((-np.ones(len(r)), (r, c)), (dim, dim)) + sp.diags(diag)
    if dim < 400: return np.linalg.eigvalsh(H.toarray())[:k]
    return np.sort(sl.eigsh(H.tocsr(), k=k, which="SA", ncv=30, tol=1e-9, v0=np.random.default_rng(1).random(dim), return_eigenvectors=False))

s3 = 3**.5/2
L = {"kagome 2x2": lattice([[1, 0], [.5, s3]], (2, 2), [[0, 0], [.5, 0], [0, .5]]),
     "triangular 4x3": lattice([[1, 0], [.5, s3]], (4, 3), [[0, 0]]),
     "pyrochlore cube": lattice(np.eye(3), (1, 1, 1), [np.array(f)+np.array(e) for f in ((0, 0, 0), (0, .5, .5), (.5, 0, .5), (.5, .5, 0)) for e in ((0, 0, 0), (0, .25, .25), (.25, 0, .25), (.25, .25, 0))])}
print("lattice, sites, bonds | N | V/t | E1-E | half the charge gap | theorem")
ok = True
for name, (n, e) in L.items():
    for N in ((4, 6) if n == 12 else (4, 8)):
        for V in (-2., 1., 2., 20.):
            E = [levels(n, e, M, V)[:2] for M in (N-1, N, N+1)]
            gap, half = E[1][1]-E[1][0], (E[0][0]+E[2][0]-2*E[1][0])/2
            good = gap >= half - 1e-7
            if abs(V) <= 2: ok &= good
            print(f"{name}, {n}, {len(e)} | {N} | {V:5.1f} | {gap:8.4f} | {half:8.4f} | {'holds' if good else 'FAILS'}{'' if abs(V) <= 2 else ' (control, outside the hypothesis)'}", flush=True)
print("peak memory MB", round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)); print("PASS" if ok else "VIOLATION")
