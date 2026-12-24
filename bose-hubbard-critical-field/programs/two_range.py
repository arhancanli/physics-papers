"""Set two, program 4, written separately from set one. Lemma 2.4.
Part 1, exact fractions: lam_2(U) >= l is proved without the formula for the root. Two bosons on the cube with the total momentum zero are described by the
distance 0, 1, 2, 3 of the two; in the orthonormal basis of the distance classes (weights 1, 3, 3, 1) the operator minus l, multiplied by a positive
diagonal, has the pivots printed here. All pivots > 0 proves lam_2 > l; for l above the root one pivot is negative (control).
Part 2, floating point: the root against a diagonalisation of two bosons on the cube, and a lower bound of rho_* from trial states (no part of a proof)."""
import itertools, math, resource, sys, time
from fractions import Fraction as F
import numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import eigsh
from scipy.optimize import minimize
t0 = time.time(); ok = True


def pivots(U, l):
    # relative motion on the cube: every one of the 3 neighbours with amplitude 2/4; on functions h(d) of the distance: (T h)(d) = (3/2) h(d) - (1/2)[d h(d-1) + (3-d) h(d+1)] + (U/8) delta_{d0} h
    w = [1, 3, 3, 1]; M = [[F(0)]*4 for _ in range(4)]
    for d in range(4):
        M[d][d] += w[d]*(F(3, 2)-l)+(U/8 if d == 0 else 0)
        if d:
            M[d][d-1] -= w[d]*F(d, 2)
        if d < 3:
            M[d][d+1] -= w[d]*F(3-d, 2)
    assert all(M[i][j] == M[j][i] for i in range(4) for j in range(4)); p = []
    for i in range(4):
        p.append(M[i][i])
        for j in range(i+1, 4):
            q = M[j][i]/M[i][i]; M[j] = [M[j][k]-q*M[i][k] for k in range(4)]
    return p


for U, r in ((F(1), F(435, 10**4)), (F(5), F(335, 10**4)), (F(10), F(258, 10**4)), (F(43, 2), F(167, 10**4))):
    p = pivots(U, r*U/3); bad = pivots(U, r*U/3+F(1, 100)); good = min(p) > 0; refused = min(bad) < 0; ok &= good and refused
    print(f'U = {U}: rho_* >= {float(r)}: pivots', ' '.join(f'{float(x):.4f}' for x in p), 'proved' if good else 'NOT proved', '; control with lam_2 + 0.01 refused:', refused)
bonds = [(x, x ^ (1 << k)) for x in range(8) for k in range(3) if not x >> k & 1]


def lam(m, U):
    if m < 2:
        return 0.
    st = np.array([np.diff([-1]+list(c)+[m+7])-1 for c in itertools.combinations(range(m+7), 7)]); key = (m+1)**np.arange(8); k = st@key; o = np.argsort(k); st = st[o]; k = k[o]
    H = sp.diags(.75*m+U/16*(st*(st-1)).sum(1)).tocsr()
    for x, y in bonds:
        j = np.nonzero(st[:, y])[0]; i = np.searchsorted(k, k[j]+key[x]-key[y]); T = sp.csr_matrix((np.sqrt(st[j, y]*(st[j, x]+1.)), (i, j)), shape=(len(k),)*2); H = H-.25*(T+T.T)
    return eigsh(H, k=1, which='SA', v0=np.ones(len(k)))[0][0] if len(k) > 100 else np.linalg.eigvalsh(H.toarray())[0]


n = np.arange(8.); low = 9


def trial(r, U, c0):                                                   # best product state with density r: its own density and energy
    f = lambda c: -6*(c[1:]@(c[:-1]*np.sqrt(n[1:])))**2+U/2*(c**2@(n*(n-1)))
    c = minimize(f, c0, method='SLSQP', bounds=[(0, 1)]*8, constraints=[{'type': 'eq', 'fun': lambda c: c@c-1}, {'type': 'eq', 'fun': lambda c: c**2@n-r}], options={'maxiter': 200, 'ftol': 1e-11}).x
    c = c/np.linalg.norm(c); return c**2@n, f(c), c


for U in (1., 5., 10., 21.5):
    L = np.array([lam(m, U) for m in range(6)]); lo = lambda r: -6*r+np.interp(8*r, np.arange(6), L); assert (np.diff(L, 2) > -1e-9).all()
    a, b = 1e-12, 1-1e-12
    for _ in range(100):
        l = (a+b)/2; a, b = (l, b) if U/64*(1/l-3/(1-l)-3/(2-l)-1/(3-l)) > 1 else (a, l)
    ok &= bool(abs(l-L[2]) < 1e-9); pts = [(0., 0.)]; c = None
    for r in np.concatenate([np.linspace(.01, .495, 50), np.linspace(.51, 1.3, 32)]):
        c0 = np.array([math.exp(-r/2)*r**(k/2)/math.sqrt(math.factorial(k)) for k in range(8)]) if c is None or U < 4 else c
        d, e, c = trial(r, U, c0); pts.append((d, e))
    P = np.array(sorted(pts)); mus = max(2*lo(.5), max((lo(.5)-e)/(.5-d) for d, e in P if d < .496)); best = 0
    for r in np.arange(.002, .5, .001):
        q = P[P[:, 0] > r+.004]
        if ((q[:, 1]-lo(r))/(q[:, 0]-r)).min() < mus:
            best = r
    low = min(low, best); print(f'floating point, U = {U}: lam_2 = {l:.6f} (root) {L[2]:.6f} (diagonalisation); mu_* >= {mus:.3f}, rho_* >= {best:.3f}', flush=True)
print('VALUE smallest', f'{low:.4f}')
print('RESULT', 'PASS' if ok else 'FAIL', 'seconds', round(time.time()-t0), 'MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//(2**20 if sys.platform == 'darwin' else 2**10))
sys.exit(0 if ok else 1)
