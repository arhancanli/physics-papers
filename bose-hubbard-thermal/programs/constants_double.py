"""Second program for the numerical constants: double precision, other formulas, slack 1e-6; and the final inequalities on a grid.

usage: python3 constants_double.py [control]
rho_c(T) is computed as T*int 1/eps (closed form of Watson's integral) plus the integral of the smooth periodic remainder
1/(exp(eps/T)-1) - T/eps by the midpoint rule, which converges exponentially.
"""
import sys
import numpy as np
from math import pi, sqrt, gamma, erf
N = 160; _c = 2 * (1 - np.cos(2 * pi * (np.arange(N) + .5) / N)); _c = _c[:N // 2]
_e = (_c[:, None, None] + _c[None, :, None] + _c[None, None, :]).ravel()
WATSON = sqrt(6) / (192 * pi ** 3) * gamma(1 / 24) * gamma(5 / 24) * gamma(7 / 24) * gamma(11 / 24) / 1.0   # int 1/eps
ZETA = sum(n ** -1.5 for n in range(1, 2000)) + 2 / sqrt(2000) + .5 * 2000 ** -1.5 + .125 * 2000 ** -2.5


def rho_c(T):
    return T * WATSON + float(np.mean(1 / np.expm1(_e / T) - T / _e))


out = []; E = 1e-6


def claim(text, ok):
    out.append(bool(ok)); print('%-86s %s' % (text, 'ok' if ok else 'NOT ACCEPTED'))


def gap_a(f, u):                                                     # f - s - (bound of f - s) at s = max(f/2, f - 12.4 sqrt(u)/f), divided by f
    s = max(f / 2, f - 12.4 * sqrt(u) / f)
    return (f - s - 4.87 * sqrt(u) / s - 1.99 * sqrt(u) - 3.15 * u / s ** 2) / f


def gap_b(eta, u, big):                                              # sigma - loss - rho in units of rho at T = (1+eta) T_c, eta <= 1
    n = (3.85 if big else 51.6) * ((1 + eta) / eta) ** 2
    if eta == 1:                                                     # all T >= 2 T_c
        return 1.5 * (1 - 2.5 * u * n * (1 if big else 1 / (2 * 2.68))) - 1
    return eta / 2 - (2 + eta / 2) * .1741 * u * sqrt(n) * (7.51 * (1 + eta) if big else sqrt(7.51 * (1 + eta)))


F = np.linspace(.01, 1, 200); ETA = np.concatenate([np.linspace(.005, .995, 199), [1.]])
if 'control' in sys.argv:
    claim('rho_c(5.58) > 1', rho_c(5.58) > 1 + E)
    claim('Theorem 1.1(a) with u <= f^4/450', min(gap_a(f, f ** 4 / 450) for f in F) > E)
    claim('Theorem 1.1(b) with u <= eta^2/40', min(gap_b(e, e * e / 40, b) for e in ETA for b in (0, 1)) > E)
    bad = sum(out); print('REFUSED: none of the changed statements is accepted' if not bad else 'ACCEPTED %d' % bad); sys.exit(0 if bad else 1)
claim('int 1/eps = %.10f (Watson), zeta(3/2) = %.8f' % (WATSON, ZETA), abs(WATSON - .2527310099) < 1e-9 and abs(ZETA - 2.6123753487) < 1e-8)
claim('constants .2274, .1741, .0486, 2.68, 7.51', pi ** 1.5 * ZETA / 64 < .2274 - E and pi ** 1.5 / 32 < .1741 - E and (4 * pi) ** -1.5 * ZETA * erf(pi / sqrt(5.6)) ** 3 > .0486 + E
      and .2274 ** (-2 / 3) > 2.68 + E and .0486 ** (-2 / 3) < 7.51 - E)
claim('rho_c(5.6) = %.6f > 1' % rho_c(5.6), rho_c(5.6) > 1 + E)
for rho, a, b in ((.01, .3011, .3012), (.1, 1.2664, 1.2665), (1, 5.5909, 5.5911), (2, 9.6896, 9.6898)):
    claim('T_c(%g) lies between %g and %g' % (rho, a, b), rho_c(a) < rho - 1e-7 and rho_c(b) > rho + 1e-7)
t = [rho_c(T) / T ** 1.5 for T in np.linspace(.05, 5.6, 112)]; claim('.0486 <= rho_c/T^(3/2) <= .2274 for T <= 5.6; found [%.4f, %.4f]' % (min(t), max(t)), min(t) > .0486 and max(t) < .2274)
claim('Theorem 1.1(a), u = f^4/610: least gap/f %.4f; also for smaller u' % min(gap_a(f, f ** 4 / 610) for f in F), min(gap_a(f, f ** 4 / c) for f in F for c in (610, 612, 615, 616, 700, 1e3, 1e4, 1e6)) > E)
claim('Theorem 1.1(b), u = eta^2/300: least gap/eta %.4f' % min(gap_b(e, e * e / 300, b) / e for e in ETA for b in (0, 1)), min(gap_b(e, e * e / 300, b) / e for e in ETA for b in (0, 1)) > E)
u = np.geomspace(1e-9, 1, 60); w = min(4.4 * x ** (1 / 3) - min(x / v + 7 * pi / 48 * 7.51 * sqrt(v) for v in np.geomspace(1e-8, 10, 4000)) for x in u); claim('Theorem 1.1(c): 4.4 u^(1/3) is not exceeded', w > 0)
print('RESULT %d of %d statements accepted' % (sum(out), len(out))); sys.exit(0 if all(out) else 1)
