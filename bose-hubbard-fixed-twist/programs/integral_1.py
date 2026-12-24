"""Plausibility test of Proposition 11.3, program 1: left side of (11.10) divided by (1-t) rho, midpoint rule with 48^3 points in one octant,
beta(p) chosen on a grid of values, multipliers optimised.  Floating point.  The PROOF of (11.10) is the certificate of the earlier paper.
Usage: integral_1.py [control]"""
import sys
import numpy as np
from scipy.optimize import minimize
CONTROL = len(sys.argv) > 1 and sys.argv[1] == 'control'
n = 48
x = (np.arange(n) + .5) * np.pi / n
c, s2 = np.cos(x), np.sin(x)**2
C = ((c[:, None, None] + c[None, :, None] + c[None, None, :]) / 3).ravel()
w = (s2[:, None, None] + s2[None, :, None] + s2[None, None, :]).ravel()
I = np.argsort(-C, kind='stable')
C, w = C[I], w[I]


def value(rho, y, q):
    t, lam, v = 1 / (1 + np.exp(-q[0])), np.exp(q[1]), 1 / (1 + np.exp(-q[2]))
    b = 1 - (2 - v) * rho + rho / v * (y - 17 / 64 * (1 - v)**2)
    m = int(np.searchsorted(-C, -t))
    if m < 200:
        return -9.
    e, M = C[:m] - t, 6 * (b - C[:m] + 43 * rho / 6)
    k0 = 2 * np.sqrt(lam * w[:m] / M)
    g = np.full(m, np.inf)
    for be in np.exp(np.linspace(-9, 2, 40)):
        k = k0 * np.sqrt(be)
        g = np.minimum(g, be + np.maximum(e + be - k, 0)**2 / (4 * k))
    return ((rho * (1 - rho) + y * rho**2) * (1 - .75 * lam) - t * rho - g.sum() / n**3) / ((1 - t) * rho)


good, worst = True, 9.
for rho in ((.5,) if CONTROL else (.1, .2, .3, .4, .5)):
    out = []
    for y in ((17 / 64,) if CONTROL else (17 / 64, .5, .99)):
        out.append(max(-minimize(lambda q: -value(rho, y, q), q0, method='Nelder-Mead', options=dict(maxiter=70)).fun for q0 in ((0., -1.5, -1.), (1., -2.5, 0.))))
    worst = min(worst, min(out))
    good &= min(out) > .0105
    if not CONTROL:
        print('rho = %.1f, y = 17/64, 0.5, 0.99:' % rho, ' '.join('%.3f' % a for a in out), 'ok' if min(out) > .0105 else 'BAD', flush=True)
if CONTROL:
    print('refuted (by this search): 0.05 in the place of 0.0105 at rho = 1/2, y = 17/64; best value found %.3f' % worst if worst < .05 else 'WRONG')
    print('RESULT CONTROLS REFUTED' if worst < .05 else 'RESULT FAIL')
else:
    print('RESULT PASS' if good else 'RESULT FAIL')
