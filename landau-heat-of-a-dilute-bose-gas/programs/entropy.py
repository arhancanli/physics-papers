# Entropy, heat and free energy of the ideal gas of Bogoliubov excitations, eps(k) = sqrt(k^4+16 pi k^2) (units: hbar = 2m = 1,
# momenta in units of sqrt(rho a), T = theta*rho*a, entropy density s = (rho a)^(3/2) sigma(theta)).
# Way 1: mode counting, two-sided sums of monotone functions.  Way 2: integral over momenta of the entropy per mode.  Way 3: derivative of the free energy.
import sys, resource
import numpy as np
from scipy.integrate import quad
from scipy.special import zeta
pi = np.pi; c0 = 4*pi**.5; bad = 0
def test(name, ok, *v):
    global bad; bad += (not ok); print('test', name, 'ok' if ok else 'FAIL', *v)
def control(name, accepted): print('CONTROL', name + ':', 'ACCEPTED' if accepted else 'refused')
def eps(k, c): return k*np.sqrt(k*k + c*c)
def lg(x): return np.log1p(-np.exp(-x)) if x > .7 else np.log(-np.expm1(-x))    # log(1-exp(-x))
def S(x): return x*np.exp(-x)/(-np.expm1(-x)) - lg(x)              # entropy of one mode, x = eps/T
def modes(e, c): return (e/c)**3/(6*pi**2)*(2/(1 + np.sqrt(1 + 4*e*e/c**4)))**1.5   # N(e), Lemma 3.2
def kint(f, t, c, disp=eps):                                           # (2 pi)^-3 int f(eps(k)/t) dk
    k0 = min(t/c, t**.5); e = min(45*t/c, 6.8*t**.5); p = [0, .1*k0, k0] + [x*k0 for x in (3, 10, 30) if x*k0 < e] + [e]   # beyond e: eps/t > 45
    return sum(quad(lambda k: k*k*f(disp(k, c)/t), a, b, epsabs=0, epsrel=1e-9, limit=200)[0] for a, b in zip(p, p[1:]) if b > a)/(2*pi**2)
def sigma(t, c=c0, disp=eps): return kint(S, t, c, disp)
def free(t, c=c0): return -t*kint(lg, t, c)      # - phi(theta) > 0
def bracket(kind, t, c=c0, n=2**21, X=80.):                            # lower and upper sums: increasing factor times decreasing factor
    x = np.linspace(0, X, n + 1); x[0] = 1e-300; h = X/n; q = np.expm1(x); up = modes(t*x, c)/x; up[0] = 0
    q[0] = 1.; dn = x/q if kind == 'F' else x*x*(q + 1)/q**2; dn[0] = 1.
    lo = h*np.dot(up[:-1], dn[1:]); hi = h*np.dot(up[1:], dn[:-1]); tail = (t/c)**3/(6*pi**2)*2*X**4*np.exp(-X)*2
    return (lo, hi + tail) if kind == 'S' else (t*lo, t*(hi + tail))
coefS = 2*pi**2/45; landau = lambda t, c=c0: coefS*(t/c)**3; ideal = lambda t: 2.5*zeta(2.5)*(t/(4*pi))**1.5
T = [.25, .5, 1., 2., 4., 10., 40.]; prev = 0; okS = okF = okQ = okB = okD = okI = okC = True; width = 0
for t in T:
    s = sigma(t); F = free(t); h = 1e-4*t; d = (free(t + h) - free(t - h))/(2*h); lo, hi = bracket('S', t); l2, h2 = bracket('F', t)
    okB &= lo <= s <= hi and l2 <= F <= h2; width = max(width, hi/lo - 1, h2/l2 - 1); okD &= abs(d/s - 1) < 1e-6
    r = s/landau(t); rF = F/(pi**2/90*t**4/c0**3); rQ = (t*s - F)/(pi**2/30*t**4/c0**3); q = s/ideal(t)
    okS &= 1 - 15/896*t*t <= r < 1; okF &= 1 - 5/448*t*t <= rF < 1; okQ &= 1 - 25/1344*t*t <= rQ < 1; okI &= prev < q < 1 and q <= .01635*t**1.5; prev = q
    okC &= (sigma(t + h) - sigma(t - h))/(2*h) <= 2*pi**2/15*t*t/c0**3*(1 + 1e-6)
    print('TABLE theta %5.2f  sigma %.6e  s/Landau %.5f  heat/Landau %.5f  s/ideal %.8f' % (t, s, r, rQ, q))
test('three ways agree: value inside the two-sided sums, relative width %.1e; derivative of the free energy to 1e-6' % width, okB and okD)
test('entropy  between 1-(15/896)theta^2 and 1 times Landau', okS); test('free energy between 1-(5/448)theta^2 and 1', okF)
test('heat between 1-(25/1344)theta^2 and 1', okQ); test('sigma\' <= (2 pi^2/15) theta^2/c0^3', okC)
test('entropy / ideal gas: below 1, below 0.01635 theta^(3/2), increasing in theta', okI)
s0 = kint(S, 1., 1e-9, lambda k, c: k*k); test('ideal gas entropy (5/2) zeta(5/2) (T/4pi)^(3/2)', abs(s0/ideal(1.) - 1) < 1e-7)
x = .05; e = (1 - sigma(x)/landau(x))/x**2/(15/896); test('15/896 is the exact leading coefficient', abs(e - 1) < 2e-3, '%.5f' % e)
ok = True
for t in (.05, .1, .25, .5):
    P = free(t, 2**.5); r = P/(pi**2/90*t**4/2**1.5); ok &= 1 - 5*pi**2/7*t*t <= r < 1; print('PI tau %.2f  Pi %.6e  Pi/Landau %.5f' % (t, P, r))
test('thermal pressure Pi(tau) between 1-(5 pi^2/7) tau^2 and 1', ok)
A0 = 512*pi**.5/15; test('constant of the pressure at T = 0', abs(A0/(8*pi)**2.5/(2*2**.5/(15*pi**2)) - 1) < 1e-13)
lam = np.linspace(1.01, 3, 199001); m = (lam**4/(lam - 1)).min()/90/(2/45); test('hard spheres: factor 64/27, attained at T\'/T = 4/3', abs(m/(64/27) - 1) < 1e-8, '%.5f; bound/ideal at theta=1: %.4f' % (m, 64/27*landau(1.)/ideal(1.)))
print('thermal free energy at theta = 1: %.3e, zero-temperature constant A0: %.2f, quotient %.2e' % (free(1.), A0, A0/free(1.)))
control('15/896 lowered by 2 per cent', sigma(.25)/landau(.25) >= 1 - .98*15/896/16)
control('sound speed 1 per cent larger', sigma(.25)/landau(.25, 1.01*c0) <= 1)
control('excitations with a gap 1 obey the law of Landau to 2 per cent at theta = 0.25', abs(sigma(.25, c0, lambda k, c: np.sqrt(1 + eps(k, c)**2))/landau(.25) - 1) < .02)
control('factor 2 instead of 64/27', m <= 2)
g = 10**np.linspace(-1, 3, 41)
for n, f in (('bog', sigma), ('landau', landau), ('ideal', ideal)): print('FIG', n, ' '.join('(%.4g,%.4g)' % (t, f(t)) for t in (g if n == 'bog' else g[::40])))
mb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3); print('peak MB %.0f' % mb)
print('RESULT ok' if not bad else 'RESULT FAILED'); sys.exit(bad > 0)
