"""Proposition 8.3 of the paper, formula (8.5), checked in floating point (this proves nothing).

For lambda = m + i eps^2, gamma = sqrt(m - lambda), b = 2 k gamma, l = L + m the program computes
   I(lambda) = int_0^oo f(r) g_{m-1}'(r) r^{2l+1} dr,
   g_0 = exp(-gamma r) 1F1(L+1-k; 2L+2; 2 gamma r),   (H^{L+j} - E_j) g_j = g_{j-1}'/r,   E_j = lambda - m + j,
   (H^l - lambda) f = 0, f(0) = 1,   H^l = -d^2/dr^2 - (2l+2)/r d/dr - b/r,
along two turned rays (spectral elements on [0,1], 1 + e^{+i th} s and 1 + e^{-i th} s) and compares I/b with
   I_1 = (-1)^m 2^L L! (2L+2m+1)!! / ((m-1)! m^{L+2}).
The second angle th = 0.45 is a check that the result does not depend on the contour."""
import math
import resource
import mpmath as mp
import numpy as np

N = 18
XK = -np.cos(np.pi * np.arange(N) / (N - 1))


def diff_matrix(x):
    n = len(x)
    c = np.ones(n)
    c[0] = c[-1] = 2
    c *= (-1.0) ** np.arange(n)
    dx = x[:, None] - x[None, :]
    d = np.outer(c, 1 / c) / (dx + np.eye(n))
    return d - np.diag(d.sum(1))


D1 = diff_matrix(XK)
D2 = D1 @ D1
VAND = np.array([np.cos(j * np.arccos(np.clip(XK, -1, 1))) for j in range(N)])
WK = np.linalg.solve(VAND, np.array([0 if j % 2 else 2 / (1 - j * j) for j in range(N)]))


class Path:
    """A polygon in the complex r-plane with Chebyshev points on every piece."""

    def __init__(self, corners):
        z = [complex(c) for c in corners]
        self.z, self.M = z, len(z) - 1
        self.h = [(z[i + 1] - z[i]) / 2 for i in range(self.M)]
        self.r = [(z[i + 1] + z[i]) / 2 + self.h[i] * XK for i in range(self.M)]

    def der(self, g):
        return [D1 @ g[i] / self.h[i] for i in range(self.M)]

    def integral(self, F):
        return sum((WK * F[i]).sum() * self.h[i] for i in range(self.M))


def rows(P, i, l, b, E):
    # r g'' + (2l+2) g' + (b + E r) g = right side
    r, h = P.r[i], P.h[i]
    return r[:, None] * D2 / h**2 + (2 * l + 2) * D1 / h + np.diag(b + E * r)


def decaying(P, l, b, E, rhs, end):
    """Solution that is regular at 0 and has the given (small) value at the far end of the upper contour."""
    n = P.M * N
    A = np.zeros((n, n), complex)
    y = np.zeros(n, complex)
    for i in range(P.M):
        A[i * N:(i + 1) * N, i * N:(i + 1) * N] = rows(P, i, l, b, E)
        y[i * N:(i + 1) * N] = rhs[i]
    for i in range(P.M - 1):  # continuity of g and g'
        a, c = i * N + N - 1, (i + 1) * N
        A[a] = 0
        A[a, a], A[a, c], y[a] = 1, -1, 0
        A[c] = 0
        A[c, i * N:(i + 1) * N] = D1[-1] / P.h[i]
        A[c, c:c + N] = -D1[0] / P.h[i + 1]
        y[c] = 0
    A[n - 1] = 0
    A[n - 1, n - 1], y[n - 1] = 1, end
    g = np.linalg.solve(A, y)
    return [g[i * N:(i + 1) * N] for i in range(P.M)]


def initial(P, l, b, E, rhs, g0, d0, regular=False):
    """Initial value problem along the path."""
    out = []
    for i in range(P.M):
        A = rows(P, i, l, b, E)
        y = np.array(rhs[i], complex)
        A[-1] = 0
        A[-1, 0], y[-1] = 1, g0
        if not (i == 0 and regular):
            A[-2], y[-2] = D1[0] / P.h[i], d0
        g = np.linalg.solve(A, y)
        out.append(g)
        g0, d0 = g[-1], (D1[-1] @ g) / P.h[i]
    return out


def jost(P, l, b, q, sign):
    """exp(+- i q r) U(l+1 -+ i b/(2q), 2l+2, -+ 2 i q r)."""
    a = l + 1 - sign * 1j * b / (2 * q)

    def e(r):
        return mp.exp(sign * 1j * q * r) * mp.hyperu(a, 2 * l + 2, -2j * sign * q * r)

    v = [np.array([complex(e(mp.mpc(z))) for z in P.r[i]]) for i in range(P.M)]
    return v, v[0][0], complex(mp.diff(e, mp.mpc(P.z[0])))


def amplitude(k, L, m, lam, th=0.6):
    gam = complex(mp.sqrt(m - lam))
    b = 2 * k * gam
    R = 60 if m == 1 else 90
    s = np.linspace(0, 1, int(R / 2.2) + 1) * R
    up = Path([0, 0.5] + [1 + z * np.exp(1j * th) for z in s])
    lo = Path([1 + z * np.exp(-1j * th) for z in s])
    co = [1.0]
    for j in range(k - 1 - L):
        co.append(co[-1] * (L + 1 - k + j) / ((2 * L + 2 + j) * (j + 1)) * 2 * gam)
    pol = np.polynomial.Polynomial(np.array(co, complex))
    dpol = pol.deriv() if len(co) > 1 else (lambda r: 0 * r)

    def dg0(r):
        return np.exp(-gam * r) * (dpol(r) - gam * pol(r))

    gu, gl = [dg0(r) for r in up.r], [dg0(r) for r in lo.r]  # g_{j-1}' on the two contours
    for j in range(1, m):
        l, E = L + j, lam - m + j
        g = decaying(up, l, b, E, [-x for x in gu], -gu[-1][-1] / (E * up.z[-1]))
        d = up.der(g)
        gL = initial(lo, l, b, E, [-x for x in gl], g[2][0], d[2][0])
        gu, gl = d, lo.der(gL)
    l, q = L + m, complex(mp.sqrt(lam))
    seg = Path([0, 0.5, 1])
    f = initial(seg, l, b, lam, [np.zeros(N)] * 2, 1.0, None, regular=True)
    f1, d1 = f[-1][-1], (D1[-1] @ f[-1]) / seg.h[-1]
    U = Path(up.z[2:])
    ep, e0, ed = jost(U, l, b, q, 1)
    em, m0, md = jost(lo, l, b, q, -1)
    cp, cm = np.linalg.solve(np.array([[e0, m0], [ed, md]]), np.array([f1, d1]))
    p = 2 * l + 1
    val = seg.integral([f[i] * gu[i] * seg.r[i]**p for i in range(2)])
    val += cp * U.integral([ep[i] * gu[i + 2] * U.r[i]**p for i in range(U.M)])
    val += cm * lo.integral([em[i] * gl[i] * lo.r[i]**p for i in range(lo.M)])
    return val / b


def closed_form(L, m):
    dfac = math.prod(range(1, 2 * L + 2 * m + 2, 2))
    return (-1)**m * 2**L * math.factorial(L) * dfac / (math.factorial(m - 1) * m**(L + 2))


if __name__ == "__main__":
    worst = 0.0
    print(" k L m   Re I/b at eps = 0.1, 0.03, 0.01, 0.003        extrapolated   I_1        other angle (eps = 0.003)")
    for k, L, m in [(1, 0, 1), (2, 0, 1), (3, 1, 1), (1, 0, 2), (2, 0, 2), (2, 1, 2), (4, 2, 2), (1, 0, 3), (2, 1, 3)]:
        v = [amplitude(k, L, m, m + 1j * e * e) for e in (0.1, 0.03, 0.01, 0.003)]
        ex = v[3] + (v[3] - v[2]) * 0.003 / 0.007
        other = amplitude(k, L, m, m + 9e-6j, th=0.45)
        c = closed_form(L, m)
        worst = max(worst, abs(ex / c - 1), abs(other / v[3] - 1))
        print(f" {k} {L} {m}  " + " ".join(f"{x.real:10.4f}" for x in v) + f"   {ex.real:10.4f}  {c:10.4f}   {other.real:10.4f}", flush=True)
    print(f"largest relative deviation (extrapolated against I_1, and between the two contours): {worst:.1e}")
    print("memory %d MB" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6))
    print("RESULT ok" if worst < 0.01 else "RESULT FAIL")
