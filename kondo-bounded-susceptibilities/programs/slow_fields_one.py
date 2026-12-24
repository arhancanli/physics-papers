"""Slowly varying fields (program one): error E of the local Green function and the free response p0 for the
logarithmic profile with amplitude 2, against the local formula of Lemma 7. Continued fractions; floating point."""
import os
import sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from scipy.linalg import eigvalsh_tridiagonal
from common import finish

bad = 0


def profile(a, t, v, R):
    """u_j = |d/dt F| and |d/dx F| for F = a log(R/r) with a smooth outer cut-off, r^2 = t^2 + j^2/v^2."""
    j = np.arange(int(v * R) + 3)
    r = np.sqrt(t * t + (j / v) ** 2)
    x = np.clip(np.log(R / r), 0, 1)
    c = x * x * (3 - 2 * x)
    return a * t / r ** 2 * c, a * c / r ** 2 * j / v ** 2


def zeta(z):
    return (z - np.sqrt(z - 2 + 0j) * np.sqrt(z + 2 + 0j)) / 2


def g_site0(z, pot, y, t0):
    R = zeta(z)
    for j in range(len(pot) - 1, 0, -1):
        R = 1 / (z + pot[j] - (1 + y[j]) ** 2 * R)
    return 1 / (z + pot[0] - (t0 * (1 + y[0])) ** 2 * R)


for ef in (0., .9):
    v = 2 * np.sin(np.arccos(-ef / 2))
    for t0 in (1., 2 ** .5):
        first, second = [], []
        for t in (4, 16, 64):
            T = 1 / (80. * t)
            u, dF = profile(2., t, v, 10 * t)
            y = np.cosh(.5 * dF) - 1
            w = np.pi * T * (2 * np.arange(4000) + 1)
            e1 = e2 = 0
            for s in (1, -1):
                for x in w[w < 6]:
                    z = ef + 1j * x
                    z1 = z + s * u[0] / 2
                    g = 1 / (z1 - t0 ** 2 * zeta(z1))
                    e1 += 2 * T * abs(g_site0(z, s * u / 2, 0 * y, t0) - g)
                    e2 += 2 * T * abs(g_site0(z, s * u / 2, y, t0) - g)
            first.append(e1 * t * t / (u[0] * (1 + np.log(t))))
            second.append(e2 * t * t / (1 + np.log(t)))
        bad += max(first + second) > 1
        print("E_F=%.1f t0=%.2f, t = 4, 16, 64:  E t^2/(h(1+log t)) without hopping twist %s ;  E t^2/(1+log t) with it %s"
              % (ef, t0, " ".join("%.3f" % x for x in first), " ".join("%.3f" % x for x in second)))
for ef in (0., .9):
    v = 2 * np.sin(np.arccos(-ef / 2))
    for t0 in (1., 2 ** .5):
        true, local, diff = [], [], []
        for t in (4, 8, 16, 32):
            n, b = 1400, 10. * t
            u, dF = profile(2., t, v, 8 * t)
            pot, hop = np.zeros(n), np.ones(n - 1)
            pot[:len(u)] = u
            hop[0] = t0
            tw = hop.copy()
            tw[:len(u)] *= np.cosh(.5 * dF)
            f = lambda d, o: np.logaddexp(0, -b * eigvalsh_tridiagonal(d, o)).sum()
            p = (sum(f(-ef - s * pot / 2, -tw) for s in (1, -1)) - 2 * f(-ef * np.ones(n), -hop)) / b
            q = (np.where(np.arange(len(u)) == 0, .5, 1.) * (u ** 2 / (4 * np.pi * v) + v / (4 * np.pi) * dF ** 2)).sum()
            true.append(p * t)
            local.append(q * t)
            diff.append((p - q) * t * t)
        bad += max(map(abs, diff)) > 1
        print("E_F=%.1f t0=%.2f, t = 4, 8, 16, 32:  p0 t = %s ; local formula times t = %s ; difference times t^2 = %s"
              % (ef, t0, " ".join("%.4f" % x for x in true), " ".join("%.4f" % x for x in local), " ".join("%.3f" % x for x in diff)))
finish(bad)
