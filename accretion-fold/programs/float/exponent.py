"""How L_crit grows with the accretion rate, for other conditions (floating point, not part of a proof).

usage: python3 exponent.py          (about ten minutes)
The equations of the paper in cgs units.  Conditions: density 3e10 g/cm^3 at 30 km, or optical depth 2/3 between 30 km and
the shock (opacity 4 pi x 1.2e-18 cm^2/g); speed above the shock: free fall, or half of it.
"""
import warnings

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, minimize_scalar

warnings.filterwarnings("ignore")
G, SUN, M = 6.674e-8, 1.989e33, 1.4 * 1.989e33
A, GAS, HEAT, COOL = 11 / 12 * 7.5657e-15, 8.314e7, 1.2e-18, 8.19e-43


def critical(rate, condition, share, RN=3e6, density=3e10):
    """largest luminosity over all shock radii, and the optical depth of this flow; share: speed above the shock divided by the free-fall speed"""
    mdot = rate * SUN

    def shock(r):
        v = share * np.sqrt(2 * G * M / r)
        rho0 = mdot / (4 * np.pi * r * r * v)
        P = lambda k: rho0 * v * v * (1 - 1 / k)
        T = lambda k: brentq(lambda T: A * T**4 + k * rho0 * GAS * T - P(k), 0, (P(k) / A) ** 0.25 * (1 + 1e-12))
        k = brentq(lambda k: 4 * A * T(k) ** 4 / (k * rho0) + 2.5 * GAS * T(k) + (v / k) ** 2 / 2 - v * v / 2, 3.9, 7.01)
        return k * rho0, T(k)

    def slopes(r, y, L):
        rho, T = np.exp(y[0]), np.exp(y[1])
        u = mdot / (4 * np.pi * r * r * rho)
        q = HEAT * L / r**2 - COOL * T**6
        Pr, Pg = A * T**4 / rho, GAS * T
        a, b, c = Pg - u * u, 4 * Pr + Pg, 2 * u * u / r - G * M / r**2
        d, e, f = -4 * Pr - u * u, 16 * Pr + 2.5 * Pg, 2 * u * u / r - G * M / r**2 - q / u
        D = a * e - b * d
        return [(c * e - b * f) / D, (a * f - d * c) / D, -4 * np.pi * HEAT * rho]

    def sonic(r, y, L):
        rho, T = np.exp(y[0]), np.exp(y[1])
        u = mdot / (4 * np.pi * r * r * rho)
        Pr, Pg = A * T**4 / rho, GAS * T
        return (Pg - u * u) * (16 * Pr + 2.5 * Pg) + (4 * Pr + Pg) * (4 * Pr + u * u) - 1e-6 * Pg**2

    dense = lambda r, y, L: y[0] - np.log(1e14)
    sonic.terminal = dense.terminal = True

    def integrate(rs, L):
        rho, T = shock(rs)
        return solve_ivp(slopes, [rs, RN], [np.log(rho), np.log(T), 0], args=(L,), method="LSODA", rtol=1e-8, atol=1e-9, events=[sonic, dense])

    def too_strong(rs, L):
        s = integrate(rs, L)
        if len(s.t_events[1]) or not np.isfinite(s.y[:, -1]).all():
            return False
        if s.t[-1] != RN:
            return True
        return np.exp(s.y[0, -1]) < density if condition == "density" else s.y[2, -1] < 2 / 3

    def luminosity(rs):
        lo, hi = 0.0, 1e53
        while not too_strong(rs, hi):
            hi *= 2
        if too_strong(rs, lo):
            return -1.0
        for _ in range(24):
            mid = 0.5 * (lo + hi)
            lo, hi = (lo, mid) if too_strong(rs, mid) else (mid, hi)
        return 0.5 * (lo + hi)

    x = np.geomspace(1.15, 60, 14)
    i = int(np.argmax([luminosity(RN * z) for z in x]))
    r = minimize_scalar(lambda z: -luminosity(RN * np.exp(z)), bounds=np.log((x[max(i - 1, 0)], x[min(i + 1, 13)])), method="bounded",
                        options=dict(xatol=3e-3))
    return -r.fun / 1e52, integrate(RN * np.exp(r.x), -r.fun * (1 - 1e-6)).y[2, -1]


for condition, share in (("density", 1), ("optical depth", 1), ("optical depth", 0.5)):
    L, depth = zip(*[critical(m, condition, share) for m in (0.3, 1.0, 2.0)])
    print("%-14s speed above the shock %.1f of free fall: L_crit(0.3, 1, 2) = %.3f %.3f %.3f e52, exponents %.2f %.2f, optical depths %.2f %.2f %.2f"
          % (condition, share, *L, np.log(L[1] / L[0]) / np.log(1 / 0.3), np.log(L[2] / L[1]) / np.log(2), *depth), flush=True)
for rate, RN, density, share in ((1, 3e6, 1e11, 1), (0.3, 6e6, 1e11, 1), (0.5, 5e6, 3e10, 0.5)):
    L, depth = critical(rate, "density", share, RN, density)
    print("rate %.1f, core %.0f km, density %.0e, speed above the shock %.1f of free fall: L_crit = %.3f e52" % (rate, RN / 1e5, density, share, L), flush=True)
print("RESULT exponent done (floating point)")
