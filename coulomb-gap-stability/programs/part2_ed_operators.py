"""Part 2. Exact diagonalisation, program A: sparse Kronecker products on the whole space, lowest levels with ARPACK.
H = sum (S^z)^2 + J sum_nn (S^x S^x + S^y S^y) + lam * ( sum_{x<y} S^z S^z/|x-y| + (w0/2) sum (S^z)^2 ), spin one, free boundary.
Usage: part2_ed_operators.py Lx Ly J lam w0   prints the three lowest levels."""
import sys, math
import numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import eigsh

def levels(Lx, Ly, J, lam, w0, count=3):
    s = math.sqrt(2.0); Sp = sp.csr_matrix(np.array([[0, s, 0], [0, 0, s], [0, 0, 0]])); z = np.array([1.0, 0, -1.0])
    pts = [(x, y) for x in range(Lx) for y in range(Ly)]; n = len(pts); dim = 3 ** n
    Z = [np.kron(np.kron(np.ones(3 ** i), z), np.ones(3 ** (n - 1 - i))) for i in range(n)]
    diag = sum((1 + lam * w0 / 2) * v * v for v in Z)
    H = sp.csr_matrix((dim, dim))
    for i in range(n):
        for j in range(i + 1, n):
            r = math.dist(pts[i], pts[j]); diag = diag + lam * Z[i] * Z[j] / r
            if r == 1:
                op = sp.kron(sp.kron(sp.kron(sp.identity(3 ** i), Sp), sp.identity(3 ** (j - i - 1))), sp.kron(Sp.T, sp.identity(3 ** (n - 1 - j))))
                H = H + (J / 2) * (op + op.T)
    H = (H + sp.diags(diag)).tocsr()
    if dim <= 800: return np.linalg.eigvalsh(H.toarray())[:count]
    shift = float(diag.min()) - 1.0
    return np.sort(eigsh(H, k=count + 3, which="SA", ncv=60, tol=1e-12, v0=np.random.default_rng(0).normal(size=dim), return_eigenvectors=False, maxiter=20000))[:count] + 0 * shift

if __name__ == "__main__":
    Lx, Ly = int(sys.argv[1]), int(sys.argv[2]); J, lam, w0 = map(float, sys.argv[3:6])
    e = levels(Lx, Ly, J, lam, w0); print("levels", *(f"{v:.12f}" for v in e), " gap", f"{e[1]-e[0]:.12f}")
