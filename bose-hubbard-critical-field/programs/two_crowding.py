"""Set two, program 1, written separately from set one. Floating point, no part of a proof.
Attack on Lemma 4.1 and Theorem 2.1 by an ascent over the field A (gradient: derivative of the lowest eigenvalue), all configurations of each particle number.
For a graph of degree D: [E(A) - lowest value of H_mu(A) - (U/4) sum_S n_x^2]/|S| must be <= C(D) = D(1+(2D+mu)/U)+(U/2+D+mu)^2/U (6 is replaced by D).
Control that must fail: C(D)/4, for a stored field on the ring of 3."""
import itertools, resource, sys, time
import numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import eigsh
from scipy.optimize import minimize
rng = np.random.default_rng(1); t0 = time.time()
graphs = {'ring3': (3, [(0, 1), (1, 2), (2, 0)]), 'ring4': (4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
          'cube': (8, [(x, x ^ (1 << k)) for x in range(8) for k in range(3) if not x >> k & 1]),
          'star6': (7, [(0, k) for k in range(1, 7)]), 'K33': (6, [(a, b) for a in range(3) for b in range(3, 6)])}


class Sector:
    def __init__(s, n, bonds, N):
        st = np.array([np.diff([-1]+list(c)+[N+n-1])-1 for c in itertools.combinations(range(N+n-1), n-1)], dtype=np.int64)
        key = (N+1)**np.arange(n, dtype=np.int64); k = st@key; o = np.argsort(k); st = st[o]; k = k[o]; s.dim = len(st); s.T = []; s.d = st.astype(float)
        for x, y in bonds:                                             # a_x^* a_y
            j = np.nonzero(st[:, y])[0]; i = np.searchsorted(k, k[j]+key[x]-key[y])
            s.T.append(sp.csr_matrix((np.sqrt(st[j, y]*(st[j, x]+1.)), (i, j)), shape=(s.dim,)*2))

    def ground(s, A, U, mu, S, cut):
        diag = (U/2*s.d*(s.d-1)-mu*s.d).sum(1)-(U/4*(s.d[:, S]**2).sum(1) if cut else 0); H = sp.diags(diag).astype(complex).tocsr()
        for a, T in zip(A, s.T):
            X = np.exp(1j*a)*T; H = H-X-X.conj().T
        if s.dim < 160:
            e, v = np.linalg.eigh(H.toarray())
        else:
            e, v = eigsh(H, k=1, which='SA', tol=1e-9, v0=np.ones(s.dim)+.1*rng.normal(size=s.dim))
        return e[0], v[:, 0]


def best(secs, A, U, mu, S, cut):
    b = (0., None, None)
    for N, s in enumerate(secs, 1):
        e, v = s.ground(A, U, mu, S, cut)
        if e < b[0]:
            b = (e, v, N)
    return b


def grad(secs, A, b):
    if b[1] is None:
        return np.zeros(len(A))
    s = secs[b[2]-1]; v = b[1]
    return np.array([2*np.imag(np.exp(1j*a)*np.vdot(v, T@v)) for a, T in zip(A, s.T)])


cases = [('ring3', .1, -1., 46, [0]), ('ring4', .1, -1.85, 13, [0, 1]), ('ring4', 21., -1., 6, [0]), ('ring4', 21., 15., 10, [0, 2]), ('ring4', 1., 0., 15, [0]),
         ('cube', .1, -2.96, 5, [0]), ('cube', 21., -1., 6, [0, 1]), ('star6', .5, -2.2, 6, [0]), ('star6', 21., -1., 5, [0]), ('K33', 2., -2., 7, [0]), ('K33', 21., 0., 7, [0, 3])]
share = occ = 0; high = 0; r3 = None
for g, U, mu, Nm, S in cases:
    n, bonds = graphs[g]; D = max(sum(x in b for b in bonds) for x in range(n)); secs = [Sector(n, bonds, N) for N in range(1, Nm+1)]
    C = D*(1+(2*D+mu)/U)+(U/2+D+mu)**2/U; nb = 1+(D+mu)/U; F = L1 = top = 0

    def f(A):
        b0 = best(secs, A, U, mu, S, 0); b1 = best(secs, A, U, mu, S, 1); f.b = (b0, b1)
        return -(b0[0]-b1[0])/len(S), -(grad(secs, A, b0)-grad(secs, A, b1))/len(S)
    for t in range(2):
        A = np.zeros(len(bonds)) if t == 0 else rng.uniform(-np.pi, np.pi, len(bonds))
        r = minimize(f, A, jac=True, method='L-BFGS-B', options={'maxiter': 10}); f(r.x)
        F = max(F, -r.fun); top = max(top, f.b[0][2] or 0, f.b[1][2] or 0)
        for A in (r.x, rng.uniform(-np.pi, np.pi, len(bonds))):
            b = best(secs, A, U, mu, S, 0)
            if b[2]:
                L1 = max(L1, (abs(b[1])**2@secs[b[2]-1].d).max()/nb)
    share = max(share, F/C); occ = max(occ, L1); high += top >= Nm
    print(f'{g:6s} U {U:5.1f} mu {mu:6.2f} S {S}: largest value {F:8.4f}, C(D) {C:8.3f}, quotient {F/C:.4f}; largest <n_x>/bound {L1:.4f}; largest N used {top}, cut {Nm}', flush=True)
n, bonds = graphs['ring3']; secs = [Sector(n, bonds, N) for N in range(1, 6)]; A = np.array([1., 1., 1.]); U, mu = 21., -1.
C = 2*(1+(4+mu)/U)+(U/2+2+mu)**2/U; c = C/4-(best(secs, A, U, mu, [0], 0)[0]-best(secs, A, U, mu, [0], 1)[0])
print(f'control: with C/4 on the ring of 3 the margin is {c:+.4f} (must be < 0)')
for k, v in (('share', share), ('occupation', occ), ('control_C', c)):
    print('VALUE', k, f'{v:.4f}')
ok = share <= 1 and occ <= 1 and high == 0 and c < -.5
print('RESULT', 'PASS' if ok else 'FAIL', 'seconds', round(time.time()-t0), 'MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//(2**20 if sys.platform == 'darwin' else 2**10))
sys.exit(0 if ok else 1)
