# Test set one: the exact computation (11.3) with a strength that is not diagonal, as an identity between matrices on the 4 x 4 torus: random phases, random diagonal V, W, random correlation matrix C with diagonal 1/2. Control: a coefficient changed by 0.05. Floating point.
import numpy as np, resource, sys
rng = np.random.default_rng(11)
L = 4; n = L*L; ix = lambda a, c: (a % L)*L+c % L; h = np.zeros((n, n), complex); worst = 0; ctl = 9
for a in range(L):
    for c in range(L):
        for y in (ix(a+1, c), ix(a, c+1)): z = np.exp(1j*rng.uniform(-3, 3)); h[ix(a, c), y] += z; h[y, ix(a, c)] += np.conj(z)
D = 4*np.eye(n)-h; ev, u = np.linalg.eigh(h); fh = lambda g: (u*g(ev))@u.conj().T
for case in range(6):
    zeta, bb = rng.uniform(.01, .2), rng.uniform(.05, .2); W = rng.random(n)+.1; W *= .9/np.linalg.eigvalsh(np.diag(W**.5)@np.linalg.inv(D+zeta*np.eye(n))@np.diag(W**.5))[-1]; V_ = rng.random(n)*.3; r = W**.5
    Gam = bb*r[:, None]*fh(lambda t: 1+.5*np.cos(t))*r[None, :]; g = np.diag(Gam).real; P0 = D+zeta*np.eye(n); P = P0+np.diag(V_)
    def parts(t): E = np.exp(g*t/2); U = E[:, None]*P0*E[None, :]+np.diag(V_-t*W*E**2); z = W/2+V_*g/(2*E**2); return E, U, np.linalg.solve(U, np.diag(E**2*z))-np.diag(g/2), z
    X = np.eye(n, dtype=complex); m = 400; t1 = rng.uniform(.3, .9); d = t1/m
    for i in range(m):
        F = lambda t, Y: -Y@parts(t)[2]; k1 = F(i*d, X); k2 = F((i+.5)*d, X+d/2*k1); k3 = F((i+.5)*d, X+d/2*k2); k4 = F((i+1)*d, X+d*k3); X = X+d/6*(k1+2*k2+2*k3+k4)
    E, U, k, z = parts(t1); Th = X@k; Y = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)); C = Y@Y.conj().T; dd = np.sqrt(2*np.diag(C).real); C = C/np.outer(dd, dd); Ch = C/np.outer(E, E); M = Th.conj().T@P@X; NN = E[:, None]*Gam*E[None, :]
    lhs = np.trace(Ch@(M+M.conj().T)).real-.5*np.trace(Th.conj().T@P@Th@np.linalg.inv(NN)).real-.5*np.trace(C@(g[:, None]*h+h*g[None, :])).real
    Ut = P0+np.diag(V_/E**2-t1*W); FF = z[:, None]*np.linalg.inv(Ut)*z[None, :]-np.diag(z*g)+.25*g[:, None]*Ut*g[None, :]; rhs = .5*(W+g*t1*W).sum()-.5*(4+zeta)*g.sum()-.5*np.trace(np.linalg.inv(Gam)@FF).real; worst = max(worst, abs(lhs-rhs)/abs(rhs))
    ctl = min(ctl, abs(lhs-rhs-.05*g.sum())/abs(rhs))
print("closing with a strength that is not diagonal: largest relative error %.1e; CONTROL (coefficient changed by 0.05) %.1e"%(worst, ctl))
print("RESULT one_closing, memory %.0f MB"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)))
