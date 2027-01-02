"""Memory guard and the local density of the cubic lattice (hopping 1, energies counted from E_F in units of `unit`)."""
import resource, sys
import numpy as np
from scipy.special import ellipkm1

def memory(limit=280):
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20
    if m > limit:
        sys.exit("STOP: %d MB" % m)
    return m

def square(E):
    """density of the square lattice, band [-4,4]; K(m) with 1-m = (E/4)^2"""
    x = np.minimum(np.abs(E) / 4, 1.)
    return np.where((x < 1) & (x > 0), ellipkm1(np.clip(x * x, 1e-300, 1)) / (2 * np.pi**2), 0.)

_x, _w = np.polynomial.legendre.leggauss(40)
_s = 20 * (np.arange(401) / 400.)            # graded panels near the singular points

def cubic(E):
    """rho_3(E) = (1/pi) int_0^pi rho_2(E + 2 cos k) dk, panels graded at the singular points of rho_2"""
    out = []
    for e in np.atleast_1d(E):
        cuts = [0., np.pi] + [np.arccos((c - e) / 2) for c in (-4., 0., 4.) if abs(c - e) < 2]
        cuts = np.sort(cuts); tot = 0.
        for a, b in zip(cuts[:-1], cuts[1:]):
            if b - a < 1e-14: continue
            m = .5 * (a + b); g = (b - a) / 2 * 3.**-np.arange(0, 14)
            for lo, hi in [(a + g[i + 1], a + g[i]) for i in range(13)] + [(b - g[i], b - g[i + 1]) for i in range(13)]:
                k = .5 * (hi - lo) * _x + .5 * (hi + lo)
                tot += .5 * (hi - lo) * (_w * square(e + 2 * np.cos(k))).sum()
        out.append(tot / np.pi)
    return np.array(out)

def bump(x, a=1., b=1.5):
    """chi: 1 for |x| <= a, 0 for |x| >= b, smooth"""
    s = np.clip((np.abs(x) - a) / (b - a), 0, 1)
    p = np.where(s < 1, np.exp(-1 / np.maximum(1 - s, 1e-12)), 0.); q = np.where(s > 0, np.exp(-1 / np.maximum(s, 1e-12)), 0.)
    return p / (p + q)
