"""Raw values against the enclosures printed by "samples" (floating point, a test and not a proof).

usage: check_samples.py RATE FILE [wrong]
The flow is computed again from the equations in cgs units (density, not entropy or Bernoulli constant; SciPy, DOP853),
written separately from the C++ programs.  With "wrong" the cooling constant is changed by 2 per cent: then violations
must appear.  Last line: RESULT samples ... violations ...
"""
import sys

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

rate, name, wrong = float(sys.argv[1]), sys.argv[2], len(sys.argv) > 3
G, SUN, M, RN, RHON = 6.674e-8, 1.989e33, 1.4 * 1.989e33, 3e6, 3e10
A_RAD, GAS, MEV = 7.5657e-15, 8.314e7, 1.1604518e10
HEAT, COOL = 1.2e-18, 8.19e-43 * (1.02 if wrong else 1.0)
MDOT = rate * SUN


def pressure(rho, T):
    return 11 / 12 * A_RAD * T**4 + rho * GAS * T


def enthalpy(rho, T):
    return 4 * (11 / 12) * A_RAD * T**4 / rho + 2.5 * GAS * T


def shock(r):
    """density and temperature behind the shock: mass, momentum and energy conserved, cold free fall above"""
    v = np.sqrt(2 * G * M / r)
    rho0 = MDOT / (4 * np.pi * r**2 * v)

    def temperature(k):
        P = rho0 * v**2 * (1 - 1 / k)
        return brentq(lambda T: pressure(k * rho0, T) - P, 0, (P * 12 / 11 / A_RAD) ** 0.25 * (1 + 1e-12), xtol=1e-3, rtol=1e-15)

    k = brentq(lambda k: enthalpy(k * rho0, temperature(k)) + (v / k) ** 2 / 2 - v**2 / 2, 4, 7.0001, xtol=1e-15, rtol=1e-15)
    return k * rho0, temperature(k)


def slopes(r, y, L):
    rho, T = np.exp(y)
    u = MDOT / (4 * np.pi * r**2 * rho)
    # unknowns: d ln rho/dr = a, d ln T/dr = b.  Momentum: u u' + P'/rho + GM/r^2 = 0; energy: (h + u^2/2 - GM/r)' = -q/u
    q = HEAT * L / r**2 - COOL * T**6
    Pr, Pg = 11 / 12 * A_RAD * T**4 / rho, GAS * T
    m11, m12, r1 = Pg - u * u, 4 * Pr + Pg, 2 * u * u / r - G * M / r**2
    m21, m22, r2 = -4 * Pr - u * u, 16 * Pr + 2.5 * Pg, 2 * u * u / r - G * M / r**2 - q / u
    det = m11 * m22 - m12 * m21
    return [(r1 * m22 - m12 * r2) / det, (m11 * r2 - m21 * r1) / det]


def ratio(q, L):
    """u(1)/J; infinity for a flow that ends at a sonic point"""

    def sonic(r, y, L):
        rho, T = np.exp(y)
        u = MDOT / (4 * np.pi * r**2 * rho)
        Pr, Pg = 11 / 12 * A_RAD * T**4 / rho, GAS * T
        return (Pg - u * u) * (16 * Pr + 2.5 * Pg) + (4 * Pr + Pg) * (4 * Pr + u * u) - 1e-6 * Pg**2

    sonic.terminal = True
    s = solve_ivp(slopes, [q * RN, RN], np.log(shock(q * RN)), args=(L * 1e52,), method="DOP853", rtol=1e-12, atol=1e-13, events=sonic)
    return RHON / np.exp(s.y[0, -1]) if s.t[-1] == RN else np.inf


random = np.random.default_rng(1)
count = violations = 0
closest = 1.0


def inside(lo, hi, value, noise=0.0):
    global count, violations, closest
    count += 1
    slack = noise + 2e-8 * max(1, abs(lo), abs(hi))
    if not lo - slack <= value <= hi + slack:
        violations += 1
    elif np.isfinite(hi - lo) and hi > lo:
        closest = min(closest, min(value - lo, hi - value) / (hi - lo))


for line in open(name):
    w = line.split()
    kind, z = w[0], [float(t) for t in w[1:]]
    if kind == "box":
        q0, rq, L0, rL = z[:4]
        for _ in range(3):
            q, L = q0 + rq * random.uniform(-1, 1), L0 + rL * random.uniform(-1, 1)
            h, k = 2e-3 * q, 2e-3 * L
            u = ratio(q, L)
            inside(z[4], z[5], u)
            um, up, um2, up2 = ratio(q - h, L), ratio(q + h, L), ratio(q - 2 * h, L), ratio(q + 2 * h, L)
            inside(z[6], z[7], (8 * (up - um) - (up2 - um2)) / (12 * h), 1e-4)
            inside(z[8], z[9], (8 * (ratio(q, L + k) - ratio(q, L - k)) - ratio(q, L + 2 * k) + ratio(q, L - 2 * k)) / (12 * k), 1e-4)
            inside(z[10], z[11], (-up2 + 16 * up - 30 * u + 16 * um - um2) / (12 * h * h), 1e-2)
    else:
        q1, q2, L, bound = z
        for _ in range(3):
            factor = random.uniform(0, 0.3)
            value = ratio(random.uniform(q1, q2), L * (1 + factor if kind == "fast" else 1 - factor))
            inside(*((bound, np.inf) if kind == "fast" else (-np.inf, bound)), value)
print(f"RESULT samples rate {rate} comparisons {count} violations {violations} smallest relative distance to a bound {closest:.3g}")
sys.exit(violations > 0)
