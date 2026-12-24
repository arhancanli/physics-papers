# Test set one: Lemma 6.1 (plaquettes) on a 6 x 6 torus with random fields, vectors and r; the currents cancel; the uniform field is close to equality; Lemma 6.4: sup sum Psi_1(W_x) against the lower bound for random fields with flux.
# Control: r larger than allowed in the branch j = 0 (a wrong "bound" that uses this branch alone) must fail. Floating point.
import numpy as np, resource, sys
from scipy.optimize import minimize
rng = np.random.default_rng(2); L = 6; V = L*L; ix = lambda a, b: (a % L)*L+b % L; pl = [(a, b) for a in range(L) for b in range(L)]
def parts(A1, A2, psi, r):
    tot = low = cur = one = 0
    for a, b in pl:
        c = [ix(a, b), ix(a+1, b), ix(a+1, b+1), ix(a, b+1)]; ph = [A1[c[0]], A2[c[1]], -A1[c[3]], -A2[c[0]]]; B = (sum(ph)+np.pi) % (2*np.pi)-np.pi; ov = [np.exp(1j*ph[i])*np.vdot(psi[c[i]], psi[c[(i+1) % 4]]) for i in range(4)]
        n = [np.vdot(psi[x], psi[x]).real for x in c]; tot += sum(n)-sum(o.real for o in ov); cur += sum(o.imag for o in ov); al = B/4+np.arange(4)*np.pi/2; f = 1-np.cos(al)+r*np.sin(al); low += f.min()*sum(n); one += f[0]*sum(n)
    return tot, low, cur, one
mn = 9; cu = 0; m1 = 9
for it in range(3000):
    sc = rng.choice([.05, .3, 1, 3]); A1, A2 = rng.normal(size=(2, V))*sc; m = rng.choice([1, 2, 4]); psi = (rng.normal(size=(V, m))+1j*rng.normal(size=(V, m)))*rng.choice([.05, .5, 1])+np.eye(m)[0]*rng.choice([0, 1]); r = rng.uniform(.05, 1); t, l, c, o = parts(A1, A2, psi, r); mn = min(mn, (t-l)/t); cu = max(cu, abs(c)/t)
print("Lemma 6.1: smallest (left-right)/left %.4f (must be >= 0); currents cancel to %.0e"%(mn, cu))
best = 9; bone = 9                                    # descent: make left/right as small as possible (few variables: patterns with period 2)
def small(x, r, which):
    A1 = np.tile(x[:4].reshape(2, 2), (3, 3)).ravel(); A2 = np.tile(x[4:8].reshape(2, 2), (3, 3)).ravel(); psi = np.zeros((V, 2), complex); u = x[8:].reshape(2, 2, 2, 2)
    for a, b in pl: psi[ix(a, b)] = u[a % 2, b % 2, :, 0]+1j*u[a % 2, b % 2, :, 1]
    t, l, c, o = parts(A1, A2, psi, r); n = (abs(psi)**2).sum(); return (t-(l if which == 0 else o))/n
for it in range(12):
    r = [.3, .6, .9][it % 3]; x0 = rng.normal(size=24); a = minimize(small, x0, args=(r, 0), method='Nelder-Mead', options=dict(maxiter=500, maxfev=500)); best = min(best, a.fun); c = minimize(small, x0, args=(r, 1), method='Nelder-Mead', options=dict(maxiter=500, maxfev=500)); bone = min(bone, c.fun)
print("descent: smallest (left-right)/sum|psi|^2 %.4f (must be >= 0); CONTROL branch j = 0 alone gives %.4f (must be negative)"%(best, bone))
def uniform(k):
    B = 2*np.pi*k/V; A1 = np.zeros(V); A2 = np.array([B*a for a, b in pl]); A1[(L-1)*L:] = [-B*L*b for b in range(L)]; return A1, A2, B
def Lap(A1, A2):
    D = np.zeros((V, V), complex)
    for a, b in pl:
        x = ix(a, b)
        for y, ph in ((ix(a+1, b), A1[x]), (ix(a, b+1), A2[x])): D[x, x] += 1; D[y, y] += 1; D[x, y] -= np.exp(1j*ph); D[y, x] -= np.exp(-1j*ph)
    return D
for k in (1, 2, 3): A1, A2, B = uniform(k); l1 = np.linalg.eigvalsh(Lap(A1, A2))[0]; r = np.tan(np.pi/4-B/4); mu = 4*(1-np.cos(B/4)+r*np.sin(B/4)); print("uniform field k = %d: sum W = l_1 L^2 = %.4f x 2 pi k, bound sum mu_r(B_p) = %.4f x 2 pi k"%(k, l1*V/(2*np.pi*k), mu*V/(2*np.pi*k)))
Ps = lambda y: np.where(y < .5, .06*y-.0565*y**1.5, .06*.5-.0565*.5**1.5)      # concave, slope 0 near y = .5
viol = 0; mr = 9
for it in range(30):
    k = rng.integers(1, 4); A1, A2, B = uniform(k); s_ = rng.choice([0, .1, .3]); A1 = A1+s_*rng.normal(size=V); A2 = A2+s_*rng.normal(size=V); Bp = np.array([(A1[ix(a, b)]+A2[ix(a+1, b)]-A1[ix(a, b+1)]-A2[ix(a, b)]+np.pi) % (2*np.pi)-np.pi for a, b in pl]); kk = round(Bp.sum()/2/np.pi)
    if kk < 1: continue
    D = Lap(A1, A2); r = .8; kp = .05; B_ = np.linspace(1e-4, 6.6, 4000); al = B_[:, None]/4+np.arange(4)*np.pi/2; m_ = 4*(1-np.cos(al)+r*np.sin(al)).min(1); lo, hi = 0., .06
    for _ in range(30): c = (lo+hi)/2; v = np.where(m_ > 0, np.minimum(Ps(np.maximum(m_, 0)), c*m_/r), c*m_/r); lo, hi = (c, hi) if (v+kp*B_**2 >= c*B_).all() else (lo, c)
    P1 = lambda y: np.minimum(Ps(y), lo*y/r); bestW = 0
    for t in range(200): w = np.exp(rng.normal(size=V)*rng.choice([0, .2, .6])); w = w*np.linalg.eigvalsh(np.diag(w**-.5)@D@np.diag(w**-.5))[0]; bestW = max(bestW, P1(w).sum())
    ratio = (bestW+kp*(Bp**2).sum())/(2*np.pi*lo*kk); mr = min(mr, ratio); viol += ratio < 1
print("Lemma 6.4: smallest (found value)/(bound) %.3f, violations %d (the found value is only a lower estimate of the supremum)"%(mr, viol))
print("RESULT one_plaquette, memory %.0f MB"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)))
