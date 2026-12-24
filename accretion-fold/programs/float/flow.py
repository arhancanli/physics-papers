"""One stationary flow in cgs units, floating point (used for the figure)."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

G, SUN, M, RN, RHON = 6.674e-8, 1.989e33, 1.4 * 1.989e33, 3e6, 3e10
A, GAS, HEAT, COOL = 11 / 12 * 7.5657e-15, 8.314e7, 1.2e-18, 8.19e-43


def free_fall(r):
    return np.sqrt(2 * G * M / r)


def solve(rate, L, q):
    mdot = rate * SUN
    r = q * RN
    v = free_fall(r)
    rho0 = mdot / (4 * np.pi * r * r * v)
    P = lambda k: rho0 * v * v * (1 - 1 / k)
    T = lambda k: brentq(lambda T: A * T**4 + k * rho0 * GAS * T - P(k), 0, (P(k) / A) ** 0.25 * (1 + 1e-12))
    k = brentq(lambda k: 4 * A * T(k) ** 4 / (k * rho0) + 2.5 * GAS * T(k) + (v / k) ** 2 / 2 - v * v / 2, 4, 7.0001)

    def slopes(r, y):
        rho, T = np.exp(y)
        u = mdot / (4 * np.pi * r * r * rho)
        q = HEAT * L * 1e52 / r**2 - COOL * T**6
        Pr, Pg = A * T**4 / rho, GAS * T
        a, b, c = Pg - u * u, 4 * Pr + Pg, 2 * u * u / r - G * M / r**2
        d, e, f = -4 * Pr - u * u, 16 * Pr + 2.5 * Pg, 2 * u * u / r - G * M / r**2 - q / u
        return [(c * e - b * f) / (a * e - b * d), (a * f - d * c) / (a * e - b * d)]

    return solve_ivp(slopes, [r, RN], np.log([k * rho0, T(k)]), method="DOP853", rtol=1e-10, atol=1e-12, dense_output=True)


def radius(rate, L, lo, hi):
    """shock radius (in units of r_n) between lo and hi for which the density at r_n is RHON"""
    return brentq(lambda q: solve(rate, L, q).y[0, -1] - np.log(RHON), lo, hi, xtol=1e-10)


def profile(rate, L, q):
    s = solve(rate, L, q)
    r = np.geomspace(q * RN, RN, 400)
    rho, T = np.exp(s.sol(r))
    u = rate * SUN / (4 * np.pi * r * r * rho)
    Pr, Pg = A * T**4 / rho, GAS * T
    c = np.sqrt(Pg + (4 * Pr + Pg) ** 2 / (12 * Pr + 1.5 * Pg))
    return r, u, c
