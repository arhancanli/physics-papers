#!/usr/bin/env python3
"""Program 2, independent of program 1. Gaussian trial functions exp(-alpha c^2), c exp(-alpha c^2); the integral over the
centre-of-mass velocity is done analytically, the angle is integrated directly, no harmonics. Usage: gaussian_check.py OUT1.json"""
import sys, json, math, resource
import numpy as np
al = np.array([-.32, -.2, -.08, .05, .3, .9, 2.2, 6.]); n = len(al)                          # trial exponents (none zero: V = grad psi up to a factor)
K = 180; h = 8.5/K; r = (np.arange(K)+.5)*h; wr = h*4/math.sqrt(math.pi)*r**2*np.exp(-r**2)   # midpoint rule
Z = 20; th = (np.arange(Z)+.5)*math.pi/Z; x, wx = np.polynomial.legendre.leggauss(Z)
def kernels(rho):
    c2, s2 = rho/(1+rho), 1/(1+rho); ab = al[:,None]+al[None,:]; L = 1+ab*c2; X = np.append(x, 1.)[None,None,None,:]; R2 = (r**2)[None,None,:,None]
    a, b, ab, L = (t[:,:,None,None] for t in (np.repeat(al[:,None], n, 1), np.repeat(al[None,:], n, 0), ab, L))
    q2 = (a*a+b*b+2*a*b*X)*R2; E = L**-1.5*np.exp(-s2*ab*R2+c2*s2*q2/L)
    F = E*(c2*(c2*s2*q2/L**2+1.5/L) - c2*s2/L*ab*R2*(1+X) + s2*R2*X)
    return E[...,-1:]-E[...,:-1], F[...,-1:]-F[...,:-1]
b1 = 1.5*(1+al)**-2.5; be = b1-1.5*(1+al)**-1.5
def taus(k, B):                                                                           # B[r,x] >= 0
    w = wr[:,None]*wx*B; DE, DV = (np.einsum('abrx,rx->ab', t, w) for t in k)
    return [float(v@np.linalg.solve(D, v)/1.5) for D, v in ((DE, be), (DV, b1))]
ok = True
def say(t, good):
    global ok; ok &= bool(good); print(('ok   ' if good else 'FAIL ')+t, flush=True)
RH = [.05, .2, 1., 5., 20.]; ker = {q: kernels(q) for q in RH}; g = np.random.default_rng(77)
w4 = wr*r**2; w4 /= w4.sum()
print('1. 500 random laws (other generator, other trial functions), mass ratios', RH); lo, up, viol = 9, 0, 0
for i in range(500):
    f = np.zeros_like(r)
    for _ in range(g.integers(1, 5)): f += g.uniform(0, 1)**3*10*np.exp(-((r-g.uniform(0, 3.5))/g.uniform(.1, 1.5))**2)
    f = (f+10**g.uniform(-3, 0))*r**g.uniform(-1.5, 2); B = f[:,None]*(g.uniform(0, 1)*(1+x)**g.integers(0, 6)+g.uniform(0, 1)*(1-x)**g.integers(0, 6)+.01)
    nu = B@(wx*(1-x)); Pm = float(w4@nu)*float(w4@(1/nu))
    for q in RH: tE, tv = taus(ker[q], B); R = tE/tv*2*q/(1+q); lo = min(lo, R); up = max(up, R/Pm); viol += (R < 1-1e-6)+(R > Pm*(1+1e-6))+(tE > (1+q)**2/(2*q)*float(w4@(1/nu))*(1+1e-6))
say('2500 cases, violations %d, smallest ratio %.8f, largest ratio/ceiling %.4f' % (viol, lo, up), viol == 0)
print('2. comparison with program 1'); d = json.load(open(sys.argv[1]))['shared']; worst = {q: 0 for q in RH}
LA = {'hard spheres': r, 'rate 1/g': 1/r, 'bump': 1+4*np.exp(-4*(r-1.5)**2)}
for name, (tE1, tv1) in d.items():
    a, t, q = name.split('|'); tE, tv = taus(ker[float(q)], LA[a][:,None]*(np.ones(Z) if t == 'even' else np.exp(1.5*x))); worst[float(q)] = max(worst[float(q)], abs(tE/tE1-1), abs(tv/tv1-1))
say('%d pairs of times (both programs give lower estimates; light particles converge slowly), largest relative difference by m/M: ' % len(d)+', '.join('%g: %.1e' % k for k in worst.items()), all(v < (3e-3 if q < 1 else 2e-4) for q, v in worst.items()))
print('3. collisions drawn at random in the laboratory frame against the formula (kinematics of unequal masses)'); dv = 0
for q in RH:
    m, M, T, ns = q, 1., 1., 400000; v = g.normal(size=(ns, 3))*math.sqrt(T/m); v1 = g.normal(size=(ns, 3))*math.sqrt(T/M); rel = v-v1; gg = np.linalg.norm(rel, axis=1)
    u = g.normal(size=(ns, 3)); u /= np.linalg.norm(u, axis=1)[:,None]; vn = (m*v+M*v1)/(m+M)+M/(m+M)*gg[:,None]*u; k = math.sqrt(m/(2*T)); rr = gg*math.sqrt(m*M/(m+M)/(2*T))
    for name, a, b_ in (('velocity', ((v-vn)**2).sum(1)*k*k, 1/(1+q)*1.5), ('energy', ((v**2).sum(1)-(vn**2).sum(1))**2*k**4, 2*q/(1+q)**2*1.5)):
        t = .5*rr*a; e = b_*float(w4@r); dv = max(dv, abs(t.mean()-e)/(t.std()/math.sqrt(ns)))
say('10 loss rates of hard spheres, largest deviation %.1f standard errors' % dv, dv < 4.5)
print('4. controls that must fail')
B = np.ones((K, Z)); tE, tv = taus(ker[1.], B); say('a floor 1 per cent higher is violated for a constant rate', tE < 1.01*tv)
D = ker[1.][0]; w = wr[:,None]*wx*r[:,None]; loss = np.einsum('abrx,rx->ab', D, w); tE = be@np.linalg.solve(loss*1.5, be)/1.5; tv = taus(ker[1.], r[:,None]*np.ones(Z))[1]
say('an extra loss of energy, 50 per cent of the elastic one, breaks the floor: ratio %.3f' % (tE/tv), tE/tv < 1)
say('a damaged result of program 1 (one time changed by 1 per cent) is refused', abs(1.01*d['hard spheres|even|1'][0]/taus(ker[1.], r[:,None]*np.ones(Z))[0]-1) > 1e-3)
m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform == 'darwin' else 1024); print('peak memory MB %.0f' % m)
print('RESULT gaussian_check '+('PASSED' if ok else 'FAILED')); sys.exit(0 if ok else 1)
