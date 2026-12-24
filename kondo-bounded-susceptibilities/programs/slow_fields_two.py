"""Slowly varying fields (program two, written separately): the smooth logarithmic profile of Section 9 with amplitude 2
and the plateau field h kappa(j/r). Long finite chains, backward elimination and tridiagonal eigenvalues; floating point."""
import math
import os
import sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from scipy.linalg import eigvalsh_tridiagonal
from common import finish


def step(x):
    x = np.clip(x, 0, 1)
    return x ** 3 * (10 - 15 * x + 6 * x * x)


def corner(d, o, z):
    """(z-h)^{-1} at the site 0 of a tridiagonal matrix."""
    r = 0j
    for j in range(len(d) - 1, 0, -1):
        r = o[j - 1] ** 2 / (z - d[j] - r)
    return 1 / (z - d[0] - r)


worst = [0, 0, 0]
for ef in (0., 1.2, -1.6):
    v = 2 * math.sin(math.acos(-ef / 2))
    rho = 1 / math.pi / v
    for t0 in (1., 2 ** .5):
        rows = []
        for t in (8, 16, 32, 64):
            b = 2. * t
            N = int(6 * b) + 4 * t
            j = np.arange(N)
            r, ell = np.sqrt(t * t + j * j / v ** 2), math.log(20 * t)
            grid = np.linspace(math.log(t) - .1, ell + .1, 6000)
            f = step(ell - grid)
            q = np.r_[0, np.cumsum((f[1:] + f[:-1]) / 2 * np.diff(grid))]
            F = 2 * np.interp(np.log(r), grid, q[-1] - q)
            u = 2 * t * step(ell - np.log(r)) / r ** 2
            y = np.r_[np.cosh(np.diff(F) / 2) - 1, 0]
            hop = np.ones(N - 1)
            hop[0] = t0
            free = lambda uu, yy: sum(np.logaddexp(0, -b * eigvalsh_tridiagonal(-s * uu / 2 - ef, -hop * (1 + yy[:-1]))).sum() for s in (1, -1)) / b
            p = free(u, y) - free(0 * u, 0 * y)
            loc = .5 * (rho / 4 * (u[0] ** 2 + 2 * (u[1:] ** 2).sum()) + 2 * v / math.pi * 2 * y.sum())
            h = .1 / t
            plateau = h * (1 - step(j / t - 1.))
            w = (2 * np.arange(int(b * 1.5)) + 1) * math.pi / b
            E = lambda uu, yy: sum(2 / b * abs(corner(-s * uu / 2, -hop * (1 + yy[:-1]), ef + 1j * x)
                                              - corner(np.zeros(N), -hop, ef + 1j * x + s * uu[0] / 2)) for x in w for s in (1, -1))
            log = 1 + math.log(t)
            rows.append((E(u, y) * t * t / log, E(plateau, 0 * y) * t * t / (h * log), (p - loc) * t * t))
        worst = [max(a, max(abs(x[i]) for x in rows)) for i, a in enumerate(worst)]
        col = lambda i: " ".join("%.3f" % x[i] for x in rows)
        print("E_F=%4.1f t0=%.2f, t = 8, 16, 32, 64:  E t^2/(1+log t) = %s ; plateau field, E t^2/(h(1+log t)) = %s ; (p0 - formula) t^2 = %s"
              % (ef, t0, col(0), col(1), col(2)), flush=True)
print("largest values: %.3f %.3f %.3f" % tuple(worst))
finish(max(worst) > 1)
