"""Closed formulas of the paper: table of delays, constants of Theorem 2, numbers of Section 1. Floating point (mpmath, numpy)."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard()
import mpmath as mp, numpy as np
mp.mp.dps = 20; AS = 24.188843265857; EV = 27.211386245988; A0 = 5.29177210903e-11
tau = lambda k, Z=1: Z/k**3*mp.re(mp.digamma(2+1j*Z/k)); sg = lambda k, Z=1: mp.im(mp.loggamma(2-1j*Z/k))
for e in (10, 20, 24.5, 25, 30, 40, 40.8, 57, 57.1, 60, 80, 100):
    k = mp.sqrt(2*e/EV); print('delay E=%g tau_as=%.4f derivative=%.4f minus_kepler=%.4f' % (e, tau(k)*AS, mp.diff(lambda x: sg(mp.sqrt(2*x)), mp.mpf(e)/EV)*AS, (tau(k)-mp.log(1/k)/k**3)*AS))
k = mp.sqrt(2*20/EV); print('logterm E=20 R=100 as=%.2f' % (-(mp.log(200*k)-1)/k**3*AS))
def H(r, k, Z): return mp.mpc(mp.coulombg(1, -Z/k, k*r), mp.coulombf(1, -Z/k, k*r))
def show(n, a, b, t): print('formula %s got=%s want=%s %s' % (n, mp.nstr(a, 10), mp.nstr(b, 10), 'ok' if abs(a-b) <= t*max(1, abs(b)) else 'BAD'))
ex = lambda f: (8*f(mp.mpf(800))-6*f(mp.mpf(400))+f(mp.mpf(200)))/3        # removes the errors of order 1/R and 1/R^2
for Z in (1, 2):
    for k in (mp.mpf('0.6'), mp.mpf('1.7')):
        y = Z/k; E = k*k/2; t = 'Z=%d,k=%s' % (Z, mp.nstr(k, 3)); C1 = mp.sqrt(2*mp.pi*y/(1-mp.exp(-2*mp.pi*y)))*mp.sqrt(1+y*y)/3
        show('matrix_element '+t, mp.quad(lambda r: mp.re(mp.coulombf(1, -y, k*r))*r*mp.exp(-Z*r), [0, 2, 5, 10, 20, 45/mp.mpf(Z)]), 6*C1*k**2*(Z*Z+k*k)**-2*mp.exp(-2*Z/k*mp.atan(k/Z)), 1e-9)
        d = lambda s: -1/s**2+mp.exp(s)/mp.expm1(s)**2-mp.exp(-s) if s > 1e-3 else mp.mpf(-13)/12+s
        show('cosine_integral '+t, mp.quadosc(lambda s: -d(s)*mp.sin(y*s), [0, mp.inf], omega=y)/y, mp.re(mp.digamma(2+1j*y))-mp.log(y), 1e-5)
        R = mp.mpf(4000); tK = mp.quad(lambda u: 2*u*u/mp.sqrt(k*k*u*u+2*Z), [0, 1, mp.sqrt(R)]); tH = lambda R: R/k-Z/k**3*(mp.log(2*k*R)-1)
        show('kepler '+t, tH(R)+tau(k, Z)-tK-3*Z*Z/(2*k**5*R), Z/k**3*(mp.re(mp.digamma(2+1j*y))-mp.log(y)), 2e-4)
        def q(r, h=mp.mpf('1e-4')):
            g = lambda r, E: abs(H(r, mp.sqrt(2*E), Z)); a = (g(r, E+h)-g(r, E-h))/(2*h); b = (g(r+h, E)-g(r-h, E))/(2*h); c = (g(r+h, E+h)-g(r-h, E+h)-g(r+h, E-h)+g(r-h, E-h))/(4*h*h); return (a*b-g(r, E)*c)/(2*k)*r*r
        show('q_R '+t, ex(q), Z/(2*k**5), 4e-3)
        D = lambda R, h=mp.mpf('1e-6'): R*(mp.arg(H(R, mp.sqrt(2*(E+h)), Z)/H(R, mp.sqrt(2*(E-h)), Z))/(2*h)-tH(R)-tau(k, Z))
        show('one_over_R '+t, ex(D), -(1/k**3+3*Z*Z/(2*k**5)), 4e-3)
# the counted electrons of Theorem 1 (first order): share of the one-photon line, mean energy, spread of the arrivals
T = 107.011; t = np.linspace(-T/2, T/2, 4001); g = np.cos(np.pi*t/T)**30; E = np.linspace(.3, 2.7, 4801); kk = np.sqrt(2*E)
gh = np.array([(g*np.cos((e-1.5)*t)).sum() for e in E]); M2 = 1/kk*(2*np.pi/kk/(1-np.exp(-2*np.pi/kk)))*(1+1/kk**2)*kk**4/(1+kk*kk)**4*np.exp(-4/kk*np.arctan(kk))
line = gh**2*M2; v = np.where(abs(E-1.5) < .6, np.cos(np.pi*(E-1.5)/1.2)**10, 0.); r = line*v*v; m = lambda f, p: (f*p).sum()/p.sum(); sd = lambda f, p: np.sqrt(m(f*f, p)-m(f, p)**2)
print('counted share=%.4f mean_eV=%.3f sd_eV=%.3f line_sd_eV=%.3f' % (r.sum()/line.sum(), m(E, r)*EV, sd(E, r)*EV, sd(E, line)*EV))
s1 = AS*1e-9/A0; print('flight 1m_ns=%.2f spread_ns=%.2f ; one as over the flight: 10cm %.2e, 1m %.2e ; relativity 1m as=%.2e' % (m(1/kk, r)*s1, sd(1/kk, r)*s1, 1/(m(1/kk, r)*s1*1e8), 1/(m(1/kk, r)*s1*1e9), m(1/kk, r)*s1*1e9*.75*m(E, r)*EV/510998.95))
G = g.copy(); G = abs(g) >= .5**.5; print('fwhm_as=%.1f' % ((t[G][-1]-t[G][0])*AS)); print('RESULT a1 done, %.0f MB' % check(250))
