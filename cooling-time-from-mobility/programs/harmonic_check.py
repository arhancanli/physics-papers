#!/usr/bin/env python3
"""Program 1. Polynomial trial functions, harmonics of the direction of the relative velocity.
Usage: harmonic_check.py OUT.json    Floating point. c = cos a G + sin a r, cos^2 a = m/(m+M).
D(F) = sum over l of Int nu_l(r) |F_l(G,r)|^2, nu_l = Int B (1 - P_l(cos chi)). Order N: N polynomials for the energy, N for the velocity."""
import sys, json, math, resource
import numpy as np
from numpy.polynomial.legendre import leggauss, legvander
from scipy.special import roots_genlaguerre, eval_genlaguerre
from scipy.optimize import minimize
from scipy.linalg import eigh
def mem():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform == 'darwin' else 1024)
    if m > 280: sys.exit('STOP: memory above 280 MB')
    return m
N = 12; LM = N + 1
xg, wg = roots_genlaguerre(24, .5); wg = wg/wg.sum(); G = np.sqrt(xg)                     # weight of |G|
pan = np.concatenate([np.linspace(0, 4, 21), np.linspace(4.5, 9, 10)]); y, wy = leggauss(7)
r = np.concatenate([(a+b)/2 + (b-a)/2*y for a, b in zip(pan[:-1], pan[1:])])
wr = np.concatenate([(b-a)/2*wy for a, b in zip(pan[:-1], pan[1:])])*4/math.sqrt(math.pi)*r**2*np.exp(-r**2)
x, wx = leggauss(24); P = legvander(x, LM).T                                              # P[l,x]
dP = np.zeros_like(P)
for l in range(1, LM+1): dP[l] = l*(x*P[l]-P[l-1])/(x**2-1)
P1 = np.sqrt(1-x**2)*dP; l_ = np.arange(LM+1)
def build(rho):
    """T_E[l,r,j,k], T_v[l,r,j,k], right side b (energy), Gram matrices; rho = m/M"""
    c, s = math.sqrt(rho/(1+rho)), math.sqrt(1/(1+rho))
    S = c*c*G[:,None,None]**2 + s*s*r[None,:,None]**2 + 2*s*c*G[:,None,None]*r[None,:,None]*x
    par = c*G[:,None,None] + s*r[None,:,None]*x; per = s*r[None,:,None]
    TE = np.zeros((LM+1, len(r), N, N)); TV = np.zeros_like(TE); U, A, Q = [], [], []
    for j in range(1, N+1):
        nrm = math.sqrt(math.gamma(j+1)*math.gamma(1.5)/math.gamma(j+1.5))
        U.append(np.einsum('grx,lx,x->lgr', nrm*eval_genlaguerre(j, .5, S), P, wx)*((2*l_+1)/2)[:,None,None])
        a = -2*nrm*eval_genlaguerre(j-1, 1.5, S)                                          # V = grad psi = 2 psi'(s) c
        A.append(np.einsum('grx,lx,x->lgr', a*par, P, wx)*((2*l_+1)/2)[:,None,None])
        k = np.where(l_ > 0, (2*l_+1)/(2*np.maximum(l_*(l_+1), 1)), 0)
        Q.append(np.einsum('grx,lx,x->lgr', a*per, P1, wx*np.sqrt(1-x**2))*k[:,None,None])
    U, A, Q = map(np.array, (U, A, Q)); n1 = 1/(2*l_+1); n2 = l_*(l_+1)/(2*l_+1)
    TE = np.einsum('jlgr,klgr,g,l->lrjk', U, U, wg, n1, optimize=True)
    TV = np.einsum('jlgr,klgr,g,l->lrjk', A, A, wg, n1, optimize=True) + np.einsum('jlgr,klgr,g,l->lrjk', Q, Q, wg, n2, optimize=True)
    b = np.zeros(N); b[0] = -math.sqrt(1.5)                                               # <e psi_1>, e = s - 3/2
    return c, s, TE, TV, b
def taus(M_, nul, vec=False):
    c, s, TE, TV, b = M_; w = wr*nul                                                      # nul[l,r]
    DE = np.tensordot(w, TE, axes=([0,1],[0,1])); DV = np.tensordot(w, TV, axes=([0,1],[0,1]))
    X, Y = np.linalg.solve(DE, b), np.linalg.solve(DV, 2*b)
    return (b@X/1.5, 2*b@Y/1.5, DE, DV, X, Y) if vec else (b@X/1.5, 2*b@Y/1.5)
w4 = wr*r**2; w4 = w4/w4.sum(); mean = lambda f: float(w4@f)                              # weight g^2 x Maxwell
def ceilings(nu, rho):
    """proved upper bounds of ratio = tau_E / floor"""
    Pm = mean(nu)*mean(1/nu); C = mean(1/nu)*(mean(nu**2)-mean(nu)**2)/mean(nu); h = Pm
    if rho >= 1 and Pm > 1+1e-13: h = 1 + 1/(1/(Pm-1) + rho**2/C)
    return Pm, h
ANG = {'isotropic': np.where(l_ > 0, 1., 0), 'forward': l_*(l_+1)/2., 'backward': (1-(-1.)**l_)/2}
z, wz = leggauss(28); Lz = legvander(z, LM).T
def random_law(g):
    lr = np.log(r); f = g.uniform(-3, 3)*lr*g.integers(0, 2)
    for _ in range(g.integers(0, 4)): f = f + g.uniform(-4, 4)*np.exp(-((lr-g.uniform(-1, 1))/g.uniform(.05, .8))**2)
    if g.integers(0, 3) == 0: f = f + g.uniform(-5, 5)*(r > g.uniform(.4, 2.5))
    ang = np.exp(g.uniform(-4, 4)*z[:,None]*np.ones_like(r) + g.uniform(-2, 2)*np.cos(g.uniform(0, 4)*lr)*z[:,None]**2)
    B = np.exp(np.clip(f, -12, 12))*ang; return np.einsum('z,zr,lz->lr', wz, B, 1-Lz)
ok = True; out = {}
def say(t, good): 
    global ok; ok &= bool(good); print(('ok   ' if good else 'FAIL ')+t, flush=True)
RH = [.05, .2, 1., 5., 20.]; Ms = {q: build(q) for q in RH}; g = np.random.default_rng(20270101)
print('1. floor and ceilings, 500 random laws, mass ratios', RH)
lo, slack, hib, wide, viol = 9, 9, 0, 0, 0
for i in range(500):
    nul = random_law(g); nu = nul[1]
    for q in RH:
        tE, tv = taus(Ms[q], nul); R = tE*2*q/(1+q)/tv; Pm, h = ceilings(nu, q); lo = min(lo, R); slack = min(slack, h-R); hib = max(hib, R)
        cE, cv = (1+q)**2/(2*q)*mean(1/nu), (1+q)*mean(1/nu)
        viol += (R < 1-1e-8) + (R > h*(1+1e-8)) + (tE > cE*(1+1e-8)) + (tv > cv*(1+1e-8)) + (tv < (1+q)/mean(nu)*(1-1e-8))
say('2500 cases, violations %d, smallest ratio %.10f, largest %.3f, smallest distance to the ceiling %.2e' % (viol, lo, hib, slack), viol == 0)
print('2. equality when nu_1 is constant, 40 random angular laws'); dev = 0
for i in range(40):
    nul = random_law(g); nul = nul/nul[1]
    for q in RH: tE, tv = taus(Ms[q], nul); dev = max(dev, abs(tE*2*q/(1+q)/tv-1), abs(tv/(1+q)-1))
say('largest deviation %.1e' % dev, dev < 1e-8)
print('3. controls that must fail')
nul = np.outer(ANG['isotropic'], np.ones_like(r)); tE, tv = taus(Ms[.2], nul)
say('floor with a factor 1.001 too large is violated', tE < 1.001*(1.2/.4)*tv)
say('floor with the masses exchanged, (m+M)/(2M), is violated at m = 5M: %.3f < %.3f' % (taus(Ms[5.], nul)[0], 6/2.*taus(Ms[5.], nul)[1]), taus(Ms[5.], nul)[0] < 3*taus(Ms[5.], nul)[1])
say('ceiling with a factor 0.999 is violated', tE > .999*1.2**2/.4)
for q in RH:                                                                              # inelastic: relative velocity drawn anew from the thermal one, constant rate
    c, s, TE, TV, b = Ms[q]; kE = sum(np.tensordot(wr, TE[l], (0, 0)) for l in range(LM+1)); kV = sum(np.tensordot(wr, TV[l], (0, 0)) for l in range(LM+1))
    S = c*c*G[:,None,None]**2 + s*s*r[None,:,None]**2 + 2*s*c*G[:,None,None]*r[None,:,None]*x; pr = c*G[:,None,None]+s*r[None,:,None]*x
    f = np.array([np.einsum('grx,r,x->g', math.sqrt(math.gamma(j+1)*math.gamma(1.5)/math.gamma(j+1.5))*eval_genlaguerre(j, .5, S), wr, wx/2) for j in range(1, N+1)])
    v = np.array([np.einsum('grx,r,x->g', -2*math.sqrt(math.gamma(j+1)*math.gamma(1.5)/math.gamma(j+1.5))*eval_genlaguerre(j-1, 1.5, S)*pr, wr, wx/2) for j in range(1, N+1)])
    DE = kE-(f*wg)@f.T; DV = kV-(v*wg)@v.T; t1, t2 = b@np.linalg.solve(DE, b), 4*b@np.linalg.solve(DV, b); R = t1/t2*2*q/(1+q)
    say('inelastic model, m/M = %-5g ratio %.6f, by hand 2m/(2m+M) = %.6f, below the floor' % (q, R, 2*q/(2*q+1)), R < 1 and abs(R-2*q/(2*q+1)) < 1e-9)
print('4. hard spheres (rate ~ g, isotropic): ratio tau_E/floor, proved ceiling'); hs = []
grid = [1e-4, 1e-3, .01, .05, .1, .2, .5, 1, 2, 5, 10, 20, 100]; MM = {q: (Ms[q] if q in Ms else build(q)) for q in grid}
for q in grid:
    tE, tv = taus(MM[q], np.outer(ANG['isotropic'], r)); hs.append([q, tE*2*q/(1+q)/tv, ceilings(r, q)[1]])
print('   '+'  '.join('%g: %.5f (%.4f)' % tuple(t) for t in hs)); out['hard_spheres'] = hs
say('ratio tends to 1 at both ends', hs[0][1]-1 < 3e-4 and hs[-1][1]-1 < 1e-4)
print('5. largest ratio for laws with |d ln nu_1/d ln g| <= 1 (local optimiser, lower estimates), ceiling 32/(9 pi) = %.5f' % (32/(9*math.pi)))
kn = np.linspace(math.log(.15), math.log(4.5), 41); W = np.maximum(0, 1-np.abs(np.clip(np.log(r), kn[0], kn[-1])[:,None]-kn)/(kn[1]-kn[0])); H = np.tril(np.ones((41, 40)), -1)*(kn[1]-kn[0]); J = W@H
def opt(q, ang):
    M_ = MM[q]; 
    def fun(t):
        nu = np.exp(J@t); tE, tv, _, _, X, Y = taus(M_, np.outer(ANG[ang], nu), True)
        ge = -np.einsum('l,lrjk,j,k->r', ANG[ang], M_[2], X, X, optimize=True)*wr*nu/1.5/tE; gv = -np.einsum('l,lrjk,j,k->r', ANG[ang], M_[3], Y, Y, optimize=True)*wr*nu/1.5/tv
        return -math.log(tE/tv*2*q/(1+q)), -((ge-gv)@J)
    best = (0, None)
    for k in range(6):
        t0 = [np.ones(40), -np.ones(40), np.where(np.arange(40) < 20, 1., -1), np.where(np.arange(40) < 20, -1., 1)][k]*.6 if k < 4 else g.uniform(-1, 1, 40)
        o = minimize(fun, t0, jac=True, bounds=[(-1, 1)]*40, method='L-BFGS-B', options={'maxiter': 200}); best = max(best, (math.exp(-o.fun), k), key=lambda a: a[0])
    return best[0]
tab = []
for q in [.01, .05, .2, .5, 1, 2, 5, 20, 100]:
    v = [opt(q, a) for a in ANG]; tab.append([q, max(v)]); print('   m/M %-5g isotropic %.5f forward %.5f backward %.5f' % (q, *v), flush=True)
out['class_max'] = tab; say('all below 32/(9 pi)', max(t[1] for t in tab) < 32/(9*math.pi))
print('5a. class constant C0: for every law of the class C = <1/nu>(<nu^2>-<nu>^2)/<nu> <= C0 (one-dimensional integrals, units nu(r0) = 1)')
rf = (np.arange(200000)+.5)*9/200000; wf = rf**4*np.exp(-rf**2); wf /= wf.sum(); best = (9, 0)
for r0 in np.arange(1.2, 1.9, .02):
    up = np.maximum(rf/r0, r0/rf); best = min(best, (float(wf@up*(wf@(up-1)**2)/(wf@(1/up))), r0))
C0 = best[0]; P0 = 32/(9*math.pi); worstC = 0
def kink(k): t = k*g.uniform(-1, 1, 40) if k < 2 else np.sign(g.uniform(-1, 1, 40)); return np.exp(J@np.clip(t, -1, 1))
for k in range(3000): nu = kink(k % 3) if k > 1 else (r if k else 1/r); worstC = max(worstC, mean(1/nu)*(mean(nu**2)-mean(nu)**2)/mean(nu))
cc = lambda q: 1+1/(1/(P0-1)+q*q/C0); out['C0'] = C0; out['class_ceiling'] = [[q, P0 if q < 1 else cc(q)] for q in grid]
say('C0 = %.4f at r0 = %.2f; largest C among 3000 laws of the class %.4f' % (*best, worstC), worstC <= C0)
say('computed maxima below 1 + 1/(1/(P0-1)+(m/M)^2/C0) for m >= M: '+', '.join('%g: %.4f' % (q, cc(q)) for q in (1, 2, 5, 10, 20, 100)), all(v <= cc(q) for q, v in tab if q >= 1))
mK, mHe, K0, N0, qe, kB, u = 38.96371-.00055, 4.00260, 21.14e-4, 2.686780e25, 1.602177e-19, 1.380649e-23, 1.660539e-27
NT = (mK+mHe)*u*K0*N0/(2*qe); print('   K+ in helium, K0 = 21.14 cm^2/(V s), 294 K: N tau_E >= %.4e s/m^3, p tau_E >= %.4f microsecond mbar; class ceiling %.4f' % (NT, NT*kB*294*1e-2*1e6, cc(mK/mHe)))
out['K'] = [NT, NT*kB*294*1e4, cc(mK/mHe)]
print('6. slowest rates instead of areas: (energy rate)/[2m/(m+M) x velocity rate], order %d' % N)
ss, ws = roots_genlaguerre(40, .5); ws = ws/ws.sum(); nr = [math.sqrt(math.gamma(j+1)*math.gamma(1.5)/math.gamma(j+1.5)) for j in range(1, N+1)]
GV = np.array([[float(ws@(4*ss*nr[i]*nr[k]*eval_genlaguerre(i, 1.5, ss)*eval_genlaguerre(k, 1.5, ss))) for k in range(N)] for i in range(N)]); rat = {q: [] for q in RH}
for i in range(100):
    nul = random_law(g)
    for q in RH:
        _, _, DE, DV, _, _ = taus(Ms[q], nul, True); rat[q].append(eigh(DE, eigvals_only=True)[0]/eigh(DV, GV, eigvals_only=True)[0]*(1+q)/(2*q))
for q in RH: print('   m/M %-5g between %.3f and %.3f' % (q, min(rat[q]), max(rat[q])))
say('no one-sided law for slowest rates: values above 1 (the reverse of what the areas suggest) occur', max(max(v) for v in rat.values()) > 1.01)
print('7. shared laws for the comparison with program 2'); sh = {}
LA = {'hard spheres': r, 'rate 1/g': 1/r, 'bump': 1+4*np.exp(-4*(r-1.5)**2)}
for n, f in LA.items():
    for an, h in (('even', 1+0*z), ('tilted', np.exp(1.5*z))):
        nul = np.einsum('z,z,r,lz->lr', wz, h, f, 1-Lz)
        for q in RH: tE, tv = taus(Ms[q], nul); sh['%s|%s|%g' % (n, an, q)] = [tE, tv]
out['shared'] = sh; out['power'] = [[a, float(np.divide(*taus(Ms[1.], np.outer(ANG['isotropic'], r**a)))), ceilings(r**a, 1.)[0], ceilings(r**a, 1.)[1]] for a in np.linspace(-1, 1, 21)]
json.dump(out, open(sys.argv[1], 'w')); print('peak memory MB %.0f' % mem()); print('RESULT harmonic_check '+('PASSED' if ok else 'FAILED')); sys.exit(0 if ok else 1)
