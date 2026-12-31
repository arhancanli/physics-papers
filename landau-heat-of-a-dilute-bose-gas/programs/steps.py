# Single steps of the proofs, floating point: Lemma 3.1 (derivatives of concave functions), the supremum in the theorem at fixed chemical
# potential, the change of the range of the potential, the two sound speeds, the sign in the last corollary.
# g(rho,T) = 4 pi a rho^2 + (rho a)^(5/2) (A0 + phi(T/(rho a))) is the main term of the free energy, not the free energy of the gas.
import sys, random, resource
import numpy as np
from scipy.optimize import minimize_scalar
pi = np.pi; c0 = 4*pi**.5; A0 = 512*pi**.5/15; bad = 0
def test(name, ok, *v):
    global bad; bad += (not ok); print('test', name, 'ok' if ok else 'FAIL', *v)
def control(name, accepted): print('CONTROL', name + ':', 'ACCEPTED' if accepted else 'refused')
X, W = np.polynomial.legendre.leggauss(400); X = 35*(X + 1); W = 35*W
def modes(e, c): return (e/c)**3/(6*pi**2)*(2/(1 + np.sqrt(1 + 4*e*e/c**4)))**1.5
def mphi(t, c=c0): return t*float(np.dot(W, modes(t*X, c)/np.expm1(X)))                  # - phi
def sigma(t, c=c0): return float(np.dot(W, modes(t*X, c)*X*np.exp(X)/np.expm1(X)**2))
# 1. Lemma 3.1.  G = -M x^2/2, band [G-D, G+D], bound 2 sqrt(M D)
M, D = 2., 1e-4; h = 2*(D/M)**.5; bound = 2*(M*D)**.5; G = lambda x: -M*x*x/2
def worst(x): return -D if x <= h else G(x) + D                                          # tangent of G-D at 0, then G+D from the meeting point h on
xs = np.linspace(-h, 3*h, 4001); v = np.array([worst(x) for x in xs]); inband = np.all(abs(v - G(xs)) <= D*(1 + 1e-9)); concave = np.all(np.diff(v, 2) <= 1e-15)
err = abs(0 - (-M*h)); test('Lemma 3.1, extremal function: concave, inside the band, error of the slope = 2 sqrt(M D)', bool(inband and concave and abs(err/bound - 1) < 1e-12), '%.6f' % (err/bound))
control('Lemma 3.1 with constant 1.9 instead of 2', err <= 1.9*(M*D)**.5)
random.seed(7); w = 0; n = 0
for _ in range(20000):                                                                   # minimum of tangents of G shifted by at most D
    ls = [(-M*x, M*x*x/2 + random.uniform(-D, D)) for x in (random.uniform(-1, 1) for _ in range(random.randint(20, 300)))]
    x = random.uniform(-.3, .3); f = lambda y: min(ls, key=lambda l: l[0]*y + l[1])
    if all(abs(f(y)[0]*y + f(y)[1] - G(y)) <= D for y in (x - h, x, x + h)): n += 1; w = max(w, abs(f(x)[0] + M*x)/bound)
test('Lemma 3.1, %d random concave functions, largest error / bound' % n, n > 1000 and w <= 1 + 1e-9, '%.3f' % w)
control('Lemma 3.1 without concavity, G + D sin(x/D)', 1/bound <= 1)
# 2. supremum over rho of mu rho - g(rho,T) at mu = 1, T = tau mu; differences only, so nothing cancels
def P(a, T, mu=1.):                                                                      # P - mu^2/(16 pi a)
    r0 = mu/(8*pi*a); r = lambda x: (x*r0*a)**2.5*(A0 - mphi(T/(x*r0*a)) if T else A0)
    o = minimize_scalar(lambda x: 4*pi*a*r0*r0*(x - 1)**2 + r(x), bounds=(.5, 2), method='bounded', options=dict(xatol=1e-13)); x0 = 1.
    best = min(o.fun, 4*pi*a*r0*r0*(x0 - 1)**2 + r(x0)); d = (r(1 + 1e-5) - r(1 - 1e-5))/(2e-5*r0); return -best, d*d/(16*pi*a)
LHY = 2*2**.5/(15*pi**2); Pi = lambda t: mphi(t, 2**.5); ok = True; T = .2
for a in (1e-1, 1e-2, 1e-3, 1e-4):
    p, second = P(a, T); e = p - (-LHY + Pi(T)); ok &= 0 < e < second; print('a sqrt(mu) = %.0e: pressure minus the three terms of the theorem %.3e, second order of the maximum %.3e' % (a, e, second))
test('supremum at fixed mu: error positive, below the second order of the maximum, last quotient', ok and abs(e/second - 1) < 1e-2, '%.4f' % (e/second))
control('thermal part taken at twice the density', abs(P(1e-4, T)[0] + LHY - 2**2.5*mphi(T*4*pi)/(8*pi)**2.5) < 1e-3*Pi(T))
control('zero-temperature term with the other sign', abs(P(1e-4, T)[0] - (LHY + Pi(T))) < 1e-3)
# 3. V_l(x) = l^-2 V(x/l): identity of the main terms, and the limit l -> 0 of the thermal pressure at a = 1/10
g = lambda a, r, T: 4*pi*a*r*r + (r*a)**2.5*(A0 - mphi(T/(r*a))); random.seed(3); w = 0
for _ in range(200):
    a, r, th, l = (10**random.uniform(-1, 1) for _ in range(4)); T1 = th*r*l*a/3; w = max(w, abs(l**-5*g(a, l**3*r, l*l*T1)/g(l*a, r, T1) - 1))
test('scaling of the potential: l^-5 g_a(l^3 rho, l^2 T) = g_la(rho,T)', w < 1e-9, '%.1e' % w)
d = [(P(.1*l, T)[0] - P(.1*l, 0)[0])/Pi(T) - 1 for l in (1, .1, .01, .001)]; print('thermal pressure / Pi - 1 for l = 1, 1/10, 1/100, 1/1000:', ' '.join('%.2e' % x for x in d))
test('thermal pressure at fixed mu tends to Pi(T/mu)', abs(d[-1]) < 1e-3 and abs(d[3]) < abs(d[2]) < abs(d[1]) < abs(d[0]))
# 4. two sound speeds from the main term, rho = 1, theta = Y^(1/20), kappa = Y^(1/8)
def speeds(Y, mass=2.):
    a = Y**(1/3); th = Y**.05; T = th*a; k = Y**.125; p = lambda r: 4*pi*a*r*r + (r*a)**2.5*(1.5*(A0 - mphi(T/(r*a))) + T/(r*a)*sigma(T/(r*a)))
    cm = (mass*(p(1 + k) - p(1 - k))/(2*k))**.5; ch = (2*pi**2*T**3/45/(a**1.5*sigma(th)))**(1/3); return ch/cm
q = [speeds(10.**-j) for j in (6, 10, 14, 18)]; print('speed from the heat / speed from the compressibility, rho a^3 = 1e-6, 1e-10, 1e-14, 1e-18:', ' '.join('%.5f' % x for x in q))
test('the two sound speeds agree in the limit', abs(q[-1] - 1) < 2e-3 and abs(q[0] - 1) > abs(q[1] - 1) > abs(q[2] - 1) > abs(q[3] - 1))
control('mass density rho instead of rho/2', abs(speeds(1e-18, 1.) - 1) < 2e-3)
# 5. at fixed T the entropy of the excitations decreases with the density
s = [r**1.5*sigma(1/r) for r in np.linspace(.2, 5, 60)]; test('entropy of the excitations decreases with the density at fixed T', bool(np.all(np.diff(s) < 0)))
mb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3); print('peak MB %.0f' % mb)
print('RESULT ok' if not bad else 'RESULT FAILED'); sys.exit(bad > 0)
