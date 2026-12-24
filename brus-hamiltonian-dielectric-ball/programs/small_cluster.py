"""Exact diagonalization of the Hamiltonian after the change to normal modes (Section 3) on the ball of 7 atoms (R^2 slightly above 1): one electron, one hole (49 states), 21 interacting
oscillator modes with at most 3 quanta in total. The lowest energy is compared with the effective operators of the paper on the 49 pair states:
   second order   h_b = T_b - e^2 V - e^2 P_b                      (Section 3: difference O(e^4))
   fourth order   h_b + e^4 Phi^*( -E'/e^2 - V - X )Phi            (Section 7: difference O(e^6) for fixed omega).
This tests the algebra of Sections 3 and 7, not the limit of large R."""
import itertools
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh, splu

EPS, TE, TH, V0 = 6., 1., .5, 1.5
CHI = 3*(EPS - 1)/(EPS + 2)/(4*np.pi)
X = np.array([p for p in itertools.product((-1, 0, 1), repeat=3) if sum(a*a for a in p) <= 1], float)
N = len(X); Np = N*N; J = 3*N; I = np.eye
d = X[:, None] - X[None]; r = np.linalg.norm(d, axis=-1)
LAP = 6*I(N) - (np.abs(r - 1) < 1e-9)
V = np.where(r > 0, 1/np.where(r > 0, r, 1), V0).ravel()
r[r == 0] = np.inf
G = d/r[..., None]**3                                                               # G[y,x] = G(y-x)
M = I(J) + CHI*np.block([[((i == j) - 3*d[..., i]*d[..., j]/r**2)/r**3 for j in range(3)] for i in range(3)])
w2, U = np.linalg.eigh(M); OM = np.sqrt(w2)
gx = np.concatenate([G[..., i] for i in range(3)], 0)
F = (gx[:, None, :] - gx[:, :, None]).reshape(J, Np)                                # field at y of the hole (z) minus that of the electron (x)
u = np.sqrt(CHI/2/OM)[:, None]*(U.T@F)
T = np.kron(TE*LAP, I(N)) + np.kron(I(N), TH*LAP); T0 = np.linalg.eigvalsh(T)[0]; Tb = T - T0*I(Np)


def exact(e2, om, nmax=3):
    st = [()]
    for n in range(1, nmax + 1): st += list(itertools.combinations_with_replacement(range(J), n))
    ix = {s: i for i, s in enumerate(st)}
    en = np.array([om*sum(OM[j] for j in s) for s in st])
    H = sp.kron(sp.csr_matrix(Tb - np.diag(e2*V)), sp.identity(len(st))) + sp.kron(sp.identity(Np), sp.diags(en))
    for j in range(J):
        a = []
        for s in st:
            if len(s) < nmax:
                t = tuple(sorted(s + (j,))); a.append((ix[t], ix[s], np.sqrt(t.count(j))))
        a = np.array(a); b = sp.csr_matrix((a[:, 2], (a[:, 0].astype(int), a[:, 1].astype(int))), shape=(len(st),)*2)
        H = H + np.sqrt(e2*om)*sp.kron(sp.diags(u[j]), b + b.T)
    return eigsh(H.tocsr(), k=1, which='SA', tol=1e-11)[0][0]                       # = E - E_g - T_0


def effective(om):
    """P_b and the matrices of Phi^*Phi, Phi^*V Phi, Phi^*X Phi."""
    Phi = np.concatenate([np.linalg.solve(Tb + om*OM[j]*I(Np), np.sqrt(om)*np.diag(u[j])) for j in range(J)], 0)
    Pb = sum(np.sqrt(om)*u[j][:, None]*Phi[j*Np:(j+1)*Np] for j in range(J))
    s2 = list(itertools.combinations_with_replacement(range(J), 2)); ix = {s: i for i, s in enumerate(s2)}
    K2 = (sp.kron(sp.identity(len(s2)), sp.csc_matrix(Tb)) + sp.diags(np.repeat([om*(OM[a] + OM[b]) for a, b in s2], Np))).tocsc()
    B = np.zeros((len(s2)*Np, Np))                                                  # omega^(1/2) b^dagger(u) Phi
    for i in range(J):
        for j in range(J):
            k = ix[tuple(sorted((i, j)))]
            B[k*Np:(k+1)*Np] += np.sqrt(om)*(np.sqrt(2) if i == j else 1.)*u[i][:, None]*Phi[j*Np:(j+1)*Np]
    X2 = B.T@splu(K2).solve(B)
    VV = sum(Phi[j*Np:(j+1)*Np].T@(V[:, None]*Phi[j*Np:(j+1)*Np]) for j in range(J))
    return Pb, Phi.T@Phi, VV, X2


ok = True
print('modes %d, Om between %.4f and %.4f, T_0 = %.5f' % (J, OM[0], OM[-1], T0))
print('  omega        e^2     E - E_g - T_0   (E-second order)/e^4   (E-fourth order)/e^6')
for lab, f in [('2', lambda e: 2.), ('0.5', lambda e: .5), ('e^2', lambda e: e)]:
    row = []
    for e2 in (.4, .2, .1, .05):
        om = f(e2); E = exact(e2, om); Pb, NN, VV, X2 = effective(om)
        h = Tb - np.diag(e2*V) - e2*Pb
        a = np.linalg.eigvalsh(h)[0]; b = np.linalg.eigvalsh(h + e2**2*(-E/e2*NN - VV - X2))[0]
        row.append(((E - a)/e2**2, (E - b)/e2**3))
        print('  %-10s   %-5g   %.8f     %9.5f              %9.6f' % (lab, e2, E, *row[-1]), flush=True)
    ok &= all(abs(x[0]) < .004 for x in row) and all(abs(x[1]) < 1.6*abs(row[0][1]) + 1e-6 for x in row)
print('RESULT PASSED' if ok else 'RESULT FAILED')
