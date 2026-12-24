"""Unheated gas (Theorem 2 of the paper): floating-point illustration, not part of a proof.

usage: python3 barotropic.py
Scaled units: G M = 1/2 and r_n = 1, so that the free-fall speed is v(r) = r**-0.5; j = 1.
"""
import numpy as np
from scipy.optimize import brentq


def identity():
    """derivative of the Bernoulli constant along the shock states, for a gas that is not a power law"""
    P = lambda d: 0.02 * d**1.2 + 0.003 * d**1.6
    h = lambda d: 0.02 * 1.2 / 0.2 * d**0.2 + 0.003 * 1.6 / 0.6 * d**0.6
    dP = lambda d: 0.02 * 1.2 * d**0.2 + 0.003 * 1.6 * d**0.6

    def state(r):  # subsonic state behind the shock
        v = r**-0.5
        f = lambda u: (v - u) - r * r * P(1 / (r * r * u))
        us = np.geomspace(1e-6, 1, 4000) * v
        for a, b in zip(us, us[1:]):
            if f(a) * f(b) < 0:
                u = brentq(f, a, b, xtol=1e-16, rtol=1e-15)
                if u * u < dP(1 / (r * r * u)):
                    return u, v
        raise ValueError

    def G(r):
        u, v = state(r)
        return u * u / 2 + h(1 / (r * r * u)) - 0.5 / r

    worst = 0
    for r in np.geomspace(0.05, 2, 12):
        u, v = state(r)
        e = 1e-4 * r
        numeric = (8 * (G(r + e) - G(r - e)) - G(r + 2 * e) + G(r - 2 * e)) / (12 * e)
        worst = max(worst, abs(numeric - (v - u) * (v - 4 * u) / (2 * r)))
    print("identity G' = (v-u)(v-4u)/(2r): largest difference %.1e" % worst)


def count(gamma, D, K):
    """shock radii r_s >= 1 whose subsonic flow has density D at r = 1 (D = v(r_n)/u_n), with the compressions"""
    h = (lambda d: K * np.log(d)) if gamma == 1 else (lambda d: K * gamma / (gamma - 1) * d ** (gamma - 1))
    B = 0.5 / D**2 + h(D) - 0.5
    top = 1 + 1 / gamma
    left = lambda k: (k - 1) * k ** (-gamma - 1)

    # behind the shock (k-1) k**(-gamma-1) = K r**((5-3 gamma)/2), v = r**-0.5: the radius as a function of the compression k
    radius = lambda k: (left(k) / K) ** (2 / (5 - 3 * gamma))

    def mismatch(k):
        r = radius(k)
        u = r**-0.5 / k
        return u * u / 2 + h(k * r**-1.5) - 0.5 / r - B

    if radius(top) <= 1:
        return []
    k1 = brentq(lambda k: radius(k) - 1, top, 1e9, xtol=1e-14, rtol=1e-14)  # shock at r = 1
    k = np.concatenate([[k1], np.geomspace(k1, top * (1 + 1e-12), 20001)[1:]])
    m = mismatch(k)
    found = [brentq(mismatch, b, a, xtol=1e-14) for a, b, p, q in zip(k, k[1:], m, m[1:]) if p * q < 0]
    if abs(m[0]) < 1e-13:
        found.insert(0, k1)

    def reaches(rs):  # subsonic down to r = 1: the energy exceeds the minimum over the speed
        x = np.linspace(1, rs, 400)
        if gamma == 1:
            least = K / 2 + K * np.log(1 / (x**2 * np.sqrt(K)))
        else:
            c2 = (K * gamma) ** (2 / (gamma + 1)) * x ** (-4 * (gamma - 1) / (gamma + 1))
            least = c2 / 2 + c2 / (gamma - 1)
        return np.all(B + 0.5 / x[:-1] - least[:-1] > 0) if rs > 1 else True

    return [(radius(x), x) for x in found if reaches(radius(x))]


def table():
    print("gamma  v/u_n   K_c/K_0   r_c/r_n    k at K_c   number of solutions at K/K_0 = 0.97, 1.0001, (1+K_c/K_0)/2, 1.0001 K_c/K_0")
    for gamma in (1.0, 1.1, 4 / 3, 1.5, 1.6):
        for D in (4.2, 8.0):
            K0 = (D - 1) * D ** (-gamma - 1)
            lo, hi = 1.0, 3 * 4 ** (-gamma - 1) / K0  # K_0 and K_1
            for _ in range(45):
                mid = 0.5 * (lo + hi)
                lo, hi = (mid, hi) if count(gamma, D, mid * K0) else (lo, mid)
            r, k = count(gamma, D, lo * K0)[0]
            numbers = [len(count(gamma, D, f * K0)) for f in (0.97, 1.0001, 0.5 * (1 + lo), 1.0001 * lo)]
            print("%.4f  %.1f  %.7f  %.5f  %.4f   %s" % (gamma, D, lo, r, k, numbers))
    a, D = 2 ** (1 / 3), 8
    print("gamma = 4/3, v/u_n = 8, closed formula of Thompson, Coughlin and Raives (their equation 25): r_c/r_n = %.5f"
          % ((9 / 16) * (a + np.sqrt(a * a - 1 + D**-2)) ** 2 / (1 - D**-2) ** 2))
    K0 = 3.2 * 4.2**-2
    print("below K_0: gamma = 1, v/u_n = 4.2, K = 0.97 K_0: (r_s/r_n, compression) =", [(round(x, 3), round(y, 2)) for x, y in count(1.0, 4.2, 0.97 * K0)])


if __name__ == "__main__":
    identity()
    table()
    print("RESULT barotropic done (floating point)")
