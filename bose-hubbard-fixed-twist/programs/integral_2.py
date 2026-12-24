"""Plausibility test of Proposition 11.3, program 2, written separately from integral_1.py: graded mesh near p = 0, the smallest b over v,
beta(p) minimised on a logarithmic grid.  Also Lemma 5.4: the best two-level product states at U = 43/2.  Floating point."""
import numpy as np
from scipy.optimize import minimize
ys = 17 / 64


def left(rho, y, t, lam, n=40):
    v = np.linspace(.005, 1, 800)
    b = (1 - (2 - v) * rho + rho * (y - ys * (1 - v)**2) / v).min()
    c1 = 1 - 3 * (1 - t)
    pm = np.arccos(c1) if c1 > -1 else np.pi                  # C_p > t implies |p_j| < pm
    s = (np.arange(n) + .5) / n
    p, dp = pm * s**1.5, pm * 1.5 * s**.5 / n
    C = np.add.outer(np.add.outer(np.cos(p), np.cos(p)), np.cos(p)) / 3
    w = np.add.outer(np.add.outer(np.sin(p)**2, np.sin(p)**2), np.sin(p)**2)
    W = np.multiply.outer(np.multiply.outer(dp, dp), dp) * 8 / (2 * np.pi)**3
    m = C > t
    C, w, W = C[m], w[m], W[m]
    e, Mb = C - t, 6 * (b - C + 43 * rho / 6)
    best = np.full(C.shape, np.inf)
    for be in np.geomspace(1e-7, 3, 80):
        k = 2 * np.sqrt(be * lam * w / Mb)
        best = np.minimum(best, be + np.maximum(e + be - k, 0)**2 / (4 * k))
    G = rho * (1 - rho) + y * rho * rho
    return (G * (1 - .75 * lam) - t * rho - (W * best).sum()) / ((1 - t) * rho)


good = True
for rho in (.0003, .01, .12, .25, .35, .45, .5):
    out = []
    for y in (ys, .6, 1.):
        f = lambda z: -left(rho, y, 1 - min(1, np.exp(z[0])), np.exp(z[1]))
        out.append(-minimize(f, [np.log(min(.95, 1.2 * rho**(2 / 3))), np.log(.1)], method='Nelder-Mead', options=dict(maxiter=60, xatol=1e-2, fatol=1e-4)).fun)
    good &= min(out) > .0105
    print('rho = %6.4f, y = 17/64, 0.6, 1:' % rho, ' '.join('%.3f' % a for a in out), 'ok' if min(out) > .0105 else 'BAD', flush=True)
low = 9.
for r in np.linspace(.002, .5, 250):
    p2 = np.geomspace(1e-9, r / 2 * .999, 4000)
    p1, p0 = r - 2 * p2, 1 - r + p2
    e = -6 * p1 * (np.sqrt(p0) + np.sqrt(2 * p2))**2 + 21.5 * p2
    low = min(low, (-e.min() / 6 - r * (1 - r)) / r**2)
good &= low > ys
print('Lemma 5.4: best product states with at most two particles per site give %.3f in the place of 17/64 = %.4f' % (low, ys), 'ok' if low > ys else 'BAD')
print('RESULT PASS' if good else 'RESULT FAIL')
