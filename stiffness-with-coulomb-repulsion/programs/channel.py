"""Exact small matrices. (1) measurement of the phase at every site: 3 sites. (2) measurement and rotation: block of m = 4 sites and one site outside."""
import numpy as np
from common import check, must_fail, end
rng = np.random.default_rng(7); sm = np.array([[0, 1.], [0, 0]]); I2 = np.eye(2)
def ops(n):
    def at(o, i):
        M = np.eye(1)
        for k in range(n): M = np.kron(M, o if k == i else I2)
        return M
    return [at(sm, i) for i in range(n)]
def state(d, rank=3):
    X = rng.normal(size=(d, rank)) + 1j*rng.normal(size=(d, rank)); X = X@X.conj().T; return X/np.trace(X).real
n = 3; S = ops(n); rho = [s.T@s-.5*np.eye(8) for s in S]; om = state(8); ev = lambda O, w: np.trace(w@O)
pos = np.array([[0, 0, 0], [1, 0, 0], [1, 1, 0.]]); far = rng.normal(size=n)
V = np.array([[0 if i == j else 1/np.linalg.norm(pos[i]-pos[j]) for j in range(n)] for i in range(n)]) + .3      # .3: the mode p = 0, charge fluctuations cost energy
Vd = V-np.diag(np.diag(V)); Wrr = .5*sum(Vd[i, j]*rho[i]@rho[j] for i in range(n) for j in range(n)); Wrs = sum(far[i]*rho[i] for i in range(n))
A = {(0, 1): .7, (1, 2): -1.9, (0, 2): 2.4}; hop = sum(np.exp(1j*t)*S[x].T@S[y]+np.exp(-1j*t)*S[y].T@S[x] for (x, y), t in A.items())
worst = [0, 0, 0, 0]
for s in (.05, .4, .9):
    k = (1-np.sqrt(1-s))/np.sqrt(s); w = (1-k*k)/(1+k*k); nt = 12; th = 2*np.pi*np.arange(nt)/nt
    K = [[(np.eye(8)+k*(np.exp(1j*t)*S[x]+np.exp(-1j*t)*S[x].T))/np.sqrt(nt*(1+k*k)) for t in th] for x in range(n)]
    def heis(O, mom={}):
        for x in range(n): O = sum(np.exp(1j*mom.get(x, 0)*t)*q.conj().T@O@q for t, q in zip(th, K[x]))
        return O
    worst[0] = max(worst[0], abs(heis(np.eye(8))-np.eye(8)).max())
    for x in range(n):
        for y in range(n):
            C = ev(S[y]@S[x].T+S[x].T@S[y], om)/2
            worst[1] = max(worst[1], abs(ev(heis(S[y], {x: 1}), om)-np.sqrt(s)/(1+k*k)*C-(x == y)*np.sqrt(s)*k*k/2/(1+k*k)))
            m = ev(heis(np.eye(8), {x: 1, y: -1} if x != y else {}), om); worst[1] = max(worst[1], abs(m-s*C-(x == y)*(1-s/2)))
    d = ev(heis(-hop+Wrr+Wrs)-(-hop+Wrr+Wrs), om); f = (1-(1+k*k)**-2)*ev(hop, om)-(1-w*w)*ev(Wrr, om)-(1-w)*ev(Wrs, om)
    worst[2] = max(worst[2], abs(d-f)); Q = sum(rho); worst[3] = max(worst[3], abs(heis(Q@Q)-w*w*Q@Q-(1-w*w)*n/4*np.eye(8)).max())
check('the channel keeps the trace (Kraus operators: completely positive)', worst[0] < 1e-13, '%.1e' % worst[0])
check('record with phase, record with record', worst[1] < 1e-13, '%.1e' % worst[1])
check('price of hops and of the repulsion, state with mixed particle numbers', worst[2] < 1e-13, '%.1e' % worst[2])
check('fluctuation of the total charge that the measurement makes', worst[3] < 1e-13, '%.1e' % worst[3])
must_fail('price formula without the repulsion', abs(d-(1-(1+k*k)**-2)*ev(hop, om)) > 1e-3)
# part 2
m, N = 4, 5; S = ops(N); d = 2**N; I = np.eye(d); num = [np.diag(s.T@s) for s in S]; NB = sum(num[:m]); gam = .8
def Ff(u): u = np.clip(u, 0, 1); return (np.sqrt(u)-np.sqrt(1-u))/(np.sqrt(u)+np.sqrt(1-u))
F = [Ff((NB-num[x])/(m-1)) for x in range(m)]; f = lambda u: 2/(1+2*np.sqrt(np.clip(u*(1-u), 0, 1)))
Rn = np.array([0 if k in (0, m) else k*(m-k)/(m-1)*(f(k/(m-1))-f((k-1)/(m-1))) for k in range(m+1)])
def jumps(rot=True, rest=True):
    J = []
    for x in range(m):
        g = F[x] if rot else 0*F[x]; J += [np.sqrt(gam/2)*S[x]*(1-g)[None, :], np.sqrt(gam/2)*S[x].T*(1+g)[None, :]]
        if rot and rest:
            M = (NB-num[x]).astype(int); J += [np.sqrt(gam)*S[x]*np.sqrt(np.maximum(Rn[np.minimum(M+1, m)], 0)/(M+1))[None, :], np.sqrt(gam)*S[x].T*np.sqrt(np.maximum(-Rn[M], 0)/np.maximum(m-M, 1))[None, :]]
    return J
def gen(O, J): return sum(j.T@O@j-.5*(j.T@j@O+O@j.T@j) for j in J)
J = jumps()
check('the mean number of particles of the block is conserved', abs(gen(np.diag(NB), J)).max() < 1e-13, '%.1e' % abs(gen(np.diag(NB), J)).max())
must_fail('no rotation: the block charge decays', abs(gen(np.diag(NB), jumps(False))+gam*np.diag(NB-m/2)).max() < 1e-13 and abs(gen(np.diag(NB), jumps(False))).max() > 1)
must_fail('rotation without the rest term', abs(gen(np.diag(NB), jumps(True, False))).max() > 1e-2)
print('   note: the square of the block number is not conserved, G N^2 up to %.3f' % abs(gen(np.diag(NB**2.), J)).max())
# one site, map by quadrature in the outcome
z, wq = np.polynomial.hermite_e.hermegauss(16); wq = wq/wq.sum(); x = 1; L = np.sqrt(gam)*S[x]; Mx = -np.sqrt(gam)*S[x]*F[x][None, :]
e1, U1 = np.linalg.eigh(L+L.T); e2, U2 = np.linalg.eigh(-1j*(L-L.T)); obs = [S[0].T@S[2], S[0], S[4].T@S[0], np.diag(NB**2.), S[4]]
err = []
for de in (.02, .01, .005):
    q = np.sqrt(de); ac = [0j*o for o in obs]; inf = [0j*o for o in obs]; no = 0
    for z1, w1 in zip(z, wq):
        for z2, w2 in zip(z, wq):
            zc = z1+1j*z2; k1 = (U1*np.exp(q*z1*e1/2-de*e1**2/4))@U1.conj().T; k2 = (U2*np.exp(q*z2*e2/2-de*e2**2/4))@U2.conj().T
            B = q/2*(np.conj(zc)*Mx-zc*Mx.T); e3, U3 = np.linalg.eigh(1j*B); K = (U3*np.exp(-1j*e3))@U3.conj().T@k2@k1*np.sqrt(w1*w2); no = no+K.conj().T@K
            for i, o in enumerate(obs): X = K.conj().T@o@K; ac[i] += X; inf[i] += q/2/np.sqrt(gam)*np.conj(zc)*X
    FS = F[x][:, None]*S[x].T; J1 = J[4*x:4*x+2]
    err.append((max(abs((a-o)/de-gen(o, J1)).max() for a, o in zip(ac, obs)), max(abs(i/de-.5*(S[x].T@o+o@S[x].T)+.5*(FS@o-o@FS)).max() for i, o in zip(inf, obs)), abs(no-I).max()))
check('measurement, then rotation by the outcome = generator + O(step); record formula with its commutator', all(1.8 < err[i][j]/err[i+1][j] < 2.2 for i in (0, 1) for j in (0, 1)) and err[2][2] < 1e-12, ' '.join('%.3f/%.3f' % e[:2] for e in err))
FS = F[x][:, None]*S[x].T
check('the record about a site outside the block is not changed', abs(FS@S[4]-S[4]@FS).max() == 0)
check('inside the block the change is at most half the largest step of F', all(abs(FS@S[y]-S[y]@FS).max()/2 <= np.diff(Ff(np.arange(m)/(m-1))).max()/2+1e-14 for y in (0, 2, 3)))
# energies: the change of W uses differences of the potential only
P = rng.normal(size=(N, 3)); Vh = np.array([[1.75 if i == j else 1/(1+np.linalg.norm(P[i]-P[j])) for j in range(N)] for i in range(N)]); ext = 3*rng.normal(size=N)+50.
r = np.array(num)-.5; Phi = Vh@r+ext[:, None]; W = .5*np.einsum('ic,ij,jc->c', r, Vh, r)+ext@r; mean = Phi[:m].mean(0)
rate = [sum(np.sum(j**2, 0) for j in J[4*x:4*x+4]) for x in range(m)]
form = sum(rate[x]*(-2*r[x]*(Phi[x]-mean)+.5*Vh[x, x]) for x in range(m)); dW = np.diag(gen(np.diag(W), J))
check('price of the repulsion = potential differences inside the block + self term', abs(form-dW).max() < 1e-11, '%.1e, with a mean potential of 50 that drops out' % abs(form-dW).max())
dW0 = np.diag(gen(np.diag(W), jumps(False))); form0 = sum(gam/2*(-2*r[x]*(Phi[x]-mean)+.5*Vh[x, x]) for x in range(m))
must_fail('the same without rotation', abs(form0-dW0).max() > 10, '%.1f' % abs(form0-dW0).max())
for a_, b_, name in ((0, 2, 'inside'), (0, 4, 'through the surface')):
    O = S[a_].T@S[b_]+S[b_].T@S[a_]; X = -gen(O, J); g = gam if b_ < m else gam/2; nz = O != 0; ex = X[nz]/O[nz]-g
    check('loss of a hop '+name+': the plain loss plus a bounded excess', abs(X[~nz]).max() < 1e-13 and ex.min() > -1.2*gam and ex.max() < 3*gam, 'excess %.3f to %.3f' % (ex.min(), ex.max()))
end()
