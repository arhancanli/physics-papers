# Contacts INSIDE a film: closed formulas (uniform disc and square) and Fourier series (disc of two rings). No mesh.
# Contacts 1, 2, 3, 4 at radius r0 and angles 0, 90, 180, 270 degrees (counter-clockwise); J from 1 to 3, J' from 2 to 4, unit currents.
# weight w = (J x J')_z ; W+ and W- are the integrals of its positive and negative part.
import numpy as np
from scipy.special import hyp2f1
from scipy.optimize import brentq

def parts(r0, pa=80, pr=60, k=12):
    """W+, W- for the uniform unit disc, polar coordinates around contact 1 on one eighth of the disc."""
    x, c = np.polynomial.legendre.leggauss(k); x = (x + 1) / 2; c = c / 2
    def comp(a, b, n): e = np.linspace(a, b, n + 1); h = np.diff(e); return (e[:-1, None] + h[:, None] * x).ravel(), (h[:, None] * c).ravel()
    pc = np.angle(np.exp(.25j * np.pi) - r0); d = 1 - r0
    p = [comp(0, pc, pa), comp(pc, np.pi, pa)]; ph = np.concatenate([q[0] for q in p]); cp = np.concatenate([q[1] for q in p])
    R = -r0 * np.cos(ph) + np.sqrt(1 - (r0 * np.sin(ph))**2); den = np.sin(ph) - np.cos(ph)
    with np.errstate(divide='ignore'): R = np.where(den > 0, np.minimum(R, r0 / np.where(den > 0, den, 1)), R)
    t, ct = comp(0, 1, pr); T = np.arcsinh(R / d)                      # s = d sinh(tau): fine near the contact
    f = lambda z: -(1 / (z - r0) - r0 / (1 - r0 * z) - 1 / (z + r0) - r0 / (1 + r0 * z)) / (2 * np.pi)
    plus = minus = 0.
    for a in range(0, len(ph), 200):
        q = slice(a, a + 200); tau = T[q, None] * t; s = d * np.sinh(tau); z = r0 + s * np.exp(1j * ph[q, None])
        w = np.imag(f(z) * np.conj(-1j * f(-1j * z))) * s * d * np.cosh(tau) * T[q, None] * ct * cp[q, None]
        plus += w[w > 0].sum(); minus -= w[w < 0].sum()
    return 8 * plus, 8 * minus

F = lambda q, s: q * hyp2f1(.25, .5, 1.25, s * q**4)                   # map of the disc to the square along a diagonal (s = 1) or an axis (s = -1)
def square_corner(d): return brentq(lambda q: F(q, 1) / F(1., 1) - (1 - 2 * d), 1e-9, 1 - 1e-15)   # contact at distance d (in sides) from both sides of a corner
def square_middle(d): return brentq(lambda q: F(q, -1) / F(1., -1) - (1 - 2 * d), 1e-9, 1 - 1e-15) # contact at distance d from the middle of a side

def rings(r0, a, si, so):
    """weights of the inner disc r < a and of the ring a < r < 1, sheet conductances si and so."""
    M = int(min(20000, 300 / -np.log(min(a, r0)))); m = np.arange(1, M, 2.); sg = np.where(m % 4 == 1, 1., -1.); rho = r0**m
    if a <= r0:
        s = si / so; al = (1 + s) / 2; q = (a / r0)**m; be = (1 - s) / 2 * q * q; L1 = m * (al - be) / (al + be); L2 = m * (rho**2 - 1) / (rho**2 + 1)
        U = 2 / np.pi / (so * (L1 - L2)); c1 = U * 2 * rho / (rho**2 + 1); ca = U * q / (al + be)
    else:
        k = so / si; A = a**(2 * m); g = ((A + 1) + k * (A - 1)) / 2; de = ((A + 1) - k * (A - 1)) / 2       # multiplied by a^(2m), a^0
        D = g * rho**2 / A + de                                                                      # (gamma rho + delta/rho) * rho
        L2 = m * (g * rho**2 / A - de) / D; U = 2 / np.pi / (si * (m - L2)); c1 = U * 2 * rho / D; ca = U * (a**m + a**-m) * rho / D
    S = lambda v: (lambda p: (p[-1] + p[-2]) / 2)(np.cumsum(v))
    return si**2 * np.pi * S(sg * m * ca**2), so**2 * np.pi * S(sg * m * (c1**2 - ca**2))

def smallest(r0, kind):
    """smallest contrast (outer ring over inner disc, or the reverse) that turns the sign, over all positions a of the jump."""
    best = (np.inf, 0, 0)
    for a in np.unique(np.r_[np.linspace(.03, .985, 60), r0 * np.linspace(.9, .999, 6), r0 + (1 - r0) * np.linspace(.01, .9, 10)]):
        for e in (1, -1):
            def g(x):
                K = np.exp(e * x); wi, wo = rings(r0, a, 1., K); return wi + (wo / K if kind == 'mobility uniform' else wo)
            xs = np.linspace(0, 9, 46); v = [g(x) for x in xs]; i = next((i for i in range(1, 46) if v[i] < 0), None)
            if i: x = brentq(g, xs[i - 1], xs[i]); best = min(best, (np.exp(x), a, e))
    return best

if __name__ == '__main__':
    bad = 0
    print('check: total weight of the uniform disc against (4/pi) arctan(r0^2); rings with equal conductance; series against quadrature')
    for r0 in (.1, .5, .75, .9375, .99):
        p, n = parts(r0); t = 4 / np.pi * np.arctan(r0**2); wi, wo = rings(r0, .6, 1, 1); e = max(abs(p - n - t), abs(wi + wo - t)); bad += e > 2e-5
        print('  r0 %.4f  W+ %.6f  W- %.6f  total %.6f  formula %.6f  two rings %.6f' % (r0, p, n, p - n, t, wi + wo))
    print('TABLE A: uniform sheet conductance, weak field: ratio of densities that suffices and is needed = W+/W-')
    ds = (1/32, 1/16, 1/8, 1/4)
    for name, h in (('square, contacts near the corners', square_corner), ('square, contacts near the middles of the sides', square_middle), ('disc of radius 1, depth d from the rim', lambda d: 1 - d)):
        print('  %-48s' % name, ' '.join('%8.4g' % (lambda q: q[0] / q[1])(parts(h(d))) for d in ds))
    print('TABLE B: disc of two rings, weak field: smallest contrast that suffices (jump at radius a; outer ring larger: +, smaller: -)')
    for kind in ('mobility uniform', 'density uniform'):
        for d in ds: k, a, e = smallest(1 - d, kind); print('  %-17s d %.5f  contrast %.4g  a %.3f  %s' % (kind, d, k, a, '+' if e > 0 else '-'))
    print('TABLE C: disc of two rings, d = 1/8, density and mobility both uneven: outer ring with conductance S times higher; factor by which its density must be lower')
    for S in (1.5, 2, 3, 5, 9.43):
        k = min((-wi / wo, a) for a in np.linspace(.03, .985, 192) for wi, wo in [rings(.875, a, 1., S)] if wo < 0); print('  S %.2f  density factor %.3g  a %.3f' % (S, k[0], k[1]))
    print('PASS' if not bad else 'FAIL'); raise SystemExit(bool(bad))
