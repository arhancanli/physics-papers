# The rest R in the proof that every part of the ground state has a condensate: does it go to zero when the system grows?
# On tori with the Coulomb force only 8 and 16 sites can be reached.  Here: a ring of M sites with the hopping -(6/M) sum_{x!=y} b_x^* b_y
# and a repulsion r rho_x rho_{x+1}: the same commutators occur.  The estimates of the proof give at least R = O(M^(-1/2)) for a bounded v(k); the numbers show 1/M.
# 2<X'F[H,X']> = C^F + R with C^F = <F[X',[H,X']]>, F = Y^k, Y = B^*B/M^2, X' = (2/M)^(1/2) sum cos(2 pi x/M) X_x.  Floating point.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import check, finish
import numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import eigsh, LinearOperator
def rest(M, r, k):
    st = np.arange(1 << M); n = ((st[:, None] >> np.arange(M)) & 1).sum(1); N = M//2
    B = {m: st[n == m] for m in range(N-2, N+2)}; pos = np.zeros(1 << M, np.int32)
    for m in B: pos[B[m]] = np.arange(len(B[m]))
    def lower(m, w):                                     # sum_v w_v b_v from m to m-1 bosons
        R, C, D = [], [], []
        for v in range(M):
            c = B[m][(B[m] >> v) & 1 == 1]; R.append(pos[c ^ (1 << v)]); C.append(pos[c]); D.append(np.full(len(c), w[v]))
        return sp.csr_matrix((np.concatenate(D), (np.concatenate(R), np.concatenate(C))), shape=(len(B[m-1]), len(B[m])))
    c = np.cos(2*np.pi*np.arange(M)/M)*(2/M)**.5/2
    S = {m: lower(m, np.ones(M)) for m in (N-1, N, N+1)}; X = {m: lower(m, c) for m in (N, N+1)}; W = {}
    for m in S: q = .5-((B[m][:, None] >> np.arange(M)) & 1); W[m] = r*(q*np.roll(q, 1, 1)).sum(1)
    H = lambda m, x: -(6/M)*(S[m].T@(S[m]@x)-m*x)+W[m]*x
    def F(m, x):
        for _ in range(k): x = S[m].T@(S[m]@x)/M**2*4
        return x
    w, u = eigsh(LinearOperator((len(B[N]),)*2, matvec=lambda x: H(N, x.ravel()), dtype=float), k=1, which="SA", tol=1e-11, ncv=14, v0=np.ones(len(B[N])))
    E, u = w[0], u[:, 0]; dn, up = X[N]@u, X[N+1].T@u; Hd, Hu = H(N-1, dn), H(N+1, up)
    whole = 2*(dn@F(N-1, Hd-E*dn)+up@F(N+1, Hu-E*up)); XX = X[N].T@dn+X[N+1]@up
    CF = F(N, u)@(2*(X[N].T@Hd+X[N+1]@Hu)-E*XX-H(N, XX)); return (whole-CF)/CF
Ms = (6, 8, 10, 12, 14, 16)
for r, k in ((1, 1), (1, 2), (3, 2)):
    y = [rest(M, r, k) for M in Ms]; a = [abs(v) for v in y]; z = [M*v for M, v in zip(Ms, a)]
    print("   r=%g, F=Y^%d: R/C^F for M=6,8,...,16: " % (r, k)+" ".join("%.3f" % v for v in y)+"; times M: "+" ".join("%.2f" % v for v in z))
    check("r=%g, F=Y^%d: |R/C^F| falls at every step, and M|R/C^F| changes by less than 4 per cent in the last step" % (r, k), all(p > q for p, q in zip(a, a[1:])) and abs(z[-1]/z[-2]-1) < .04)
y = [rest(M, 1, M//2) for M in Ms]; print("   r=1, F=Y^(M/2): "+" ".join("%.3f" % v for v in y))
check("a power that grows with the system, F=Y^(M/2), which the proof does not allow: R/C^F falls like 1/M", abs(y[-1]) > .8*abs(y[0]), True)
finish()
