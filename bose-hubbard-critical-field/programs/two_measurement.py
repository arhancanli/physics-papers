"""Set two, program 2, written separately from set one. Floating point, no part of a proof.
(1) Section 8 on two sites, Fock space cut at q-1 bosons per site, q = 10 and 14: a random state with 3 bosons, weak measurement of P = f_1 a_1 + f_2 a_2 + h.c.:
change of the energy against the exact formula and the bound of the cost, the means (8.4), the Cauchy-Schwarz step.
(2) The local operations in the proof of Lemma 7.2: two copies of a bond in their exact ground state. After the operation with M_+- = (cos uY +- sin uY)/2^(1/2)
and the twist +-s u f the energy never falls below twice the ground state energy, for finite u, s; and for small u the change is u^2 times the expression in the text.
Controls that must fail: the formula without the term with U; the second-order expression with half of the double commutator."""
import resource, sys, time
import numpy as np
t0 = time.time()


def run(q, U, mu, f, sg, A, seed):
    a = np.diag(np.sqrt(np.arange(1., q)), 1); I = np.eye(q); a1 = np.kron(a, I); a2 = np.kron(I, a); num = np.diag(np.arange(q)*1.); n1 = np.kron(num, I); n2 = np.kron(I, num); O = np.eye(q*q)
    H = -(np.exp(1j*A)*a1.T@a2+np.exp(-1j*A)*a2.T@a1)+U/2*(n1@(n1-O)+n2@(n2-O))-mu*(n1+n2)
    r = np.random.default_rng(seed); w = np.zeros(q*q, complex); k = np.nonzero((n1+n2).diagonal() == 3)[0]; w[k] = r.normal(size=len(k))+1j*r.normal(size=len(k)); w /= np.linalg.norm(w)
    P = f[0]*a1+f[1]*a2; P = P+P.conj().T; p, V = np.linalg.eigh(P); w_ = V.conj().T@w; g = np.exp(-(p[:, None]-p[None])**2/8/sg**2)
    Q = lambda X: np.vdot(w_, ((V.conj().T@X@V)*g)@w_); ev = lambda X: np.vdot(w, X@w)
    change = (Q(H)-ev(H)).real; s2 = abs(f)**2/(4*sg**2); pu = U/2*sum(4*s2[i]*ev([n1, n2][i]).real+3*s2[i]**2 for i in (0, 1))
    formula = 2*np.real(-np.exp(1j*A)*f[0]*np.conj(f[1]))/(4*sg**2)-mu*s2.sum()+pu
    ns = max(ev(n1).real, ev(n2).real); cost = ((6+abs(mu))/4+U/2*(ns+1))/sg**2*(abs(f)**2).sum(); psi = [ev((P@x+x@P)/2) for x in (a1, a2)]; pb = np.sqrt(ev(P@P).real*(ns+1))
    z = np.linspace(-14, 14, 401); dz = z[1]-z[0]; kz = (2*np.pi*sg**2)**-.25*np.exp(-(z[:, None]-p[None])**2/4/sg**2); KW = kz*w_[None]; X1 = V.conj().T@a1@V
    mean = np.einsum('zi,ij,zj->z', KW.conj(), X1, KW, optimize=True); pz = (abs(KW)**2).sum(1); left = (abs(mean)**2/np.maximum(pz, 1e-300)).sum()*dz
    return change, formula, cost, abs((z*mean).sum()*dz-psi[0]), abs(Q(a1)-ev(a1)), max(map(abs, psi))/pb, left-abs(psi[0])**2/(ev(P@P).real+sg**2), pu


rng = np.random.default_rng(5); err = mean = 0; ratio = 0; ok = True; c1 = 9e9
for t in range(8):
    U = [.1, 21.][t % 2]; mu = [-5.5, 3.][t//2 % 2]; sg = [1., .7][t//4]; f = rng.normal(size=2)+1j*rng.normal(size=2); f *= sg*rng.uniform(.3, .8)/abs(f).max(); A = rng.uniform(-3, 3)
    r = [run(q, U, mu, f, sg, A, t) for q in (10, 14)]; x = r[1]; e = abs(x[0]-x[1])/(1+abs(x[1])); err = max(err, e); mean = max(mean, x[3], x[4]); ratio = max(ratio, x[0]/x[2])
    ok &= x[0] <= x[2] and x[5] <= 1 and x[6] > -1e-6
    if t == 1:
        c1 = x[1]-x[7]-x[0]
    print(f'(1) U {U} mu {mu} sigma {sg}: change of the energy, q = 10: {r[0][0]:.5f}, q = 14: {x[0]:.5f}, formula {x[1]:.5f}, bound {x[2]:.3f}', flush=True)
print(f'(1) largest relative error {err:.1e}, means {mean:.1e}, change/bound <= {ratio:.2f}; control without the term with U: {c1:.3f} (must be < 0)')
# (2) sites x, y in copies 1, 2; modes 1x 1y 2x 2y; q = 4 levels suffice for one boson in each copy
q = 4; a = np.diag(np.sqrt(np.arange(1., q)), 1); I = np.eye(q); op = []
for k in range(4):
    M = np.ones((1, 1))
    for j in range(4):
        M = np.kron(M, a if j == k else I)
    op.append(M)
a1x, a1y, a2x, a2y = op; hop1 = a1x.T@a1y+a2x.T@a2y; hop1 = hop1+hop1.T; T = 1j*(a1x.T@a2y+a2x.T@a1y); T = T+T.conj().T; nn = [np.diag(o.T@o) for o in op]; tot = sum(nn)
floor = 9e9; second = 0; c2 = 0
for t in range(60):
    U = 10**rng.uniform(0, 1.3); mu = rng.uniform(-.95, -.95+min(.2*U, 1.2)); K = np.diag(sum(U/2*n*(n-1)-mu*n for n in nn))-hop1
    i1 = np.nonzero(tot == 2)[0]; s1 = np.nonzero((nn[0]+nn[1] == 1) & (nn[2]+nn[3] == 1))[0]
    e, V = np.linalg.eigh(K[np.ix_(s1, s1)]); E2 = min(np.linalg.eigvalsh(K[np.ix_(j, j)])[0] for j in (np.nonzero(tot == k)[0] for k in range(5)))
    if e[0] > E2+1e-10:
        continue                                                       # one boson in each copy is not the ground state
    p = np.zeros(len(tot)); p[s1] = V[:, 0]; h = rng.normal(size=(2, 2)); Y = 1j*(h[0, 0]*a1x.T@a2x+h[0, 1]*a1x.T@a2y+h[1, 0]*a1y.T@a2x+h[1, 1]*a1y.T@a2y); Y = Y+Y.conj().T
    j = i1; y, B = np.linalg.eigh(Y[np.ix_(j, j)]); Kj = K[np.ix_(j, j)]; Tj = T[np.ix_(j, j)]; hj = hop1[np.ix_(j, j)]; pj = p[j]; s = rng.normal()*2; Yj = Y[np.ix_(j, j)]
    dc = np.vdot(pj, (2*Yj@Kj@Yj-Yj@Yj@Kj-Kj@Yj@Yj)@pj).real; an = np.vdot(pj, (Yj@Tj+Tj@Yj)@pj).real; G = np.vdot(pj, hj@pj).real; form = dc/2-s*an+s*s/2*G; half = dc/4-s*an+s*s/2*G

    def change(u):
        tt = 0
        for sign in (1, -1):
            v = B@((np.cos(u*y)+sign*np.sin(u*y))/2**.5*(B.conj().T@pj)); c = np.sqrt(max(0, 1-(s*u)**2)); tt += np.vdot(v, Kj@v+(1-c)*hj@v-sign*s*u*Tj@v).real
        return tt-E2
    for u in (.02, .1, .3, .9/max(1, abs(s))):
        floor = min(floor, change(u))
    u = 1e-3; second = max(second, abs(change(u)/u**2-form)/(1+abs(form))); c2 = max(c2, abs(change(u)/u**2-half)/(1+abs(half)))
print(f'(2) smallest energy above twice the ground state energy after an operation {floor:.1e}; second order, largest relative error {second:.1e}; control with half of the double commutator {c2:.2f} (must be > 0.1)')
for k, v in (('formula', err), ('means', mean), ('cost', ratio), ('operation', floor), ('second', second), ('control_cost', c1), ('control_second', c2)):
    print('VALUE', k, f'{v:.4g}')
ok = ok and err < 2e-3 and mean < 1e-5 and ratio <= 1 and floor > -1e-10 and second < 1e-4 and c1 < -.5 and c2 > .1
print('RESULT', 'PASS' if ok else 'FAIL', 'seconds', round(time.time()-t0), 'MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//(2**20 if sys.platform == 'darwin' else 2**10))
sys.exit(0 if ok else 1)
