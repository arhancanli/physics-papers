"""Integrals over the Brillouin zone: Watson's integral, e_1, the T^4 coefficient, the entropy of free magnons, theta (floating point)."""
from math import *
import numpy as np
bad = 0
def chk(name, ok):
    global bad
    bad += not ok; print('  %-60s %s' % (name, 'ok' if ok else 'VIOLATED'))
# Watson's integral int 1/(1-gamma) = int_0^infty I_0(t/3)^3 exp(-t) dt ; exp(-x) I_0(x) as the mean of exp(-x(1-cos)) over a circle
th = (np.arange(4000)+.5)*pi/4000; i0e = lambda x: np.exp(-x*(1-np.cos(th))).mean()
u, wt = np.polynomial.legendre.leggauss(60); W = 0.
for a, b in [(0, 1), (1, 4), (4, 16), (16, 64), (64, 256)]: W += sum((b-a)/2*w*i0e((a+b)/6+(b-a)/6*x)**3 for x, w in zip(u, wt))
T0 = 256.; asym = (2*pi/3)**-1.5; W += asym*(2/sqrt(T0)+9/8*2/3*T0**-1.5)            # I_0(x)e^-x = (2 pi x)^-1/2 (1+1/(8x)+...), x = t/3
print('int 1/(1-gamma) = %.7f, G_0 = %.7f' % (W, W/6)); chk('agrees with 1.5163860 to 1e-5', abs(W-1.5163860) < 1e-5)
# Gauss-Legendre nodes for each k_i in (0, pi), graded with k = pi a/(a+b), a = u^3, b = (1-u)^3, because w_k has a cone at 0 and at Q
u, wt = np.polynomial.legendre.leggauss(56); u, wt = (u+1)/2, wt/2; a, b = u**3, (1-u)**3; wt = wt*3*(u*(1-u))**2/(a+b)**2
s, c = 2*np.sin(pi*a/(a+b)/2)**2, 2*np.sin(pi*b/(a+b)/2)**2                                    # 1-cos k and 1+cos k without cancellation
s3 = lambda x: (x[:, None, None]+x[None, :, None]+x[None, None, :])/3
wt = wt[:, None, None]*wt[None, :, None]*wt[None, None, :]; avg = lambda x: (wt*x).sum()
r = np.sqrt(s3(s)*s3(c)); w = 6*r
print('e_1 = %.6f' % (3*(avg(r)-1)), ' int (1-gamma^2)^(-1/2) = %.5f <= %.5f' % (avg(1/r), sqrt(W)))
v = 2*sqrt(3); c0 = pi**2/45/v**3; print('c_0 = pi^2/(45 (2 sqrt 3)^3) = %.10f' % c0)
F = lambda t: t*avg(np.log(-np.expm1(-w/t)))
for t in (.1, .2, .3, .5, 1.): print('  t = %.1f   -F(t)/(c_0 t^4) = %.4f' % (t, -F(t)/c0/t**4))
chk('T^4 coefficient within 1 per cent at t = 0.1', abs(-F(.1)/c0/.1**4-1) < .01)
G = lambda x: (1+x)*np.log1p(x)-x*np.log(x)
for t in (.3, .8):
    a, b = avg(G(1/np.expm1(w/t))), -(F(t+1e-4)-F(t-1e-4))/2e-4; chk('int G(n_k) = -F\'(t) at t = %.1f: %.7f, %.7f' % (t, a, b), abs(a/b-1) < 1e-5)
for t in (.2, .5, 1.):
    th_ = 6*avg(1/np.expm1(w/t)/w); chk('theta(t)/t^2 at t = %.1f: %.4f <= 0.27' % (t, th_/t**2), th_ < .27*t**2)
nu = avg(.5/r/np.tanh(w/2))-.5; chk('nu at T = S: %.4f <= 0.369' % nu, nu < .369)
print('RESULT ok' if not bad else 'RESULT FAIL')
