#!/usr/bin/env python3
"""Part 4: floating-point checks of the elementary estimates of Sections 3 and 7 and of the constant in Theorem 1.3.

(a) T(t.y) = R/(s+1) t.S               (b) the divergence identity (7.7)
(c) the bound (7.5) on the second-order Taylor remainder w2, over random points, K, R, alpha
(d) erf(Kr)/r is w_K for alpha = 1; the Legendre coefficients of w_K are >= 0 (up to rounding); formula (3.9) for r^-alpha
(e) the integrals of the two kernels      (f) the cap energy: c = 0.21 for alpha = 1
usage: part4_kernels.py             exit code 0 if every test passes
       part4_kernels.py --control   the linear term is left out of w2; test (c) must fail (exit code 1)
"""
import math
import sys
import numpy as np
from numpy.polynomial.legendre import Legendre, leggauss
from scipy.special import erf, gamma, gammainc, gammaln

control = "--control" in sys.argv
rng = np.random.default_rng(1)
ok = True


def test(name, cond):
    global ok
    ok &= bool(cond)
    print(("PASS " if cond else "FAIL ") + name)


def wj(sq, K, al, j):
    """j-th derivative in u = x.y of w_K, as a function of sq = r^2 = 2R^2 - 2u."""
    a = al / 2 + j; sq = np.maximum(sq, 1e-300); X = K * K * sq; small = X < 1e-8
    v = np.where(small, K ** (2 * a) / a, gammainc(a, np.where(small, 1, X)) * gamma(a) * np.where(small, 1.0, sq) ** (-a))
    return 2 ** j * v / gamma(al / 2)


def sup_ratio(linear, R, n=200000):
    """largest |w2| / [K^(al+2) (1+K r)^(-al-2) (1+d)^(al+6)] over random x, y, z, K, alpha."""
    K = np.exp(rng.uniform(np.log(1 / R), 0, n)); al = rng.uniform(.5, 2.5, n)
    x = np.zeros((n, 3)); x[:, 2] = R

    def near(p, sd):
        v = p + sd[:, None] * rng.normal(size=(n, 3))
        return R * v / np.linalg.norm(v, axis=1)[:, None]
    z = near(x, np.exp(rng.uniform(-2, np.log(2 * R), n))); y = near(z, np.exp(rng.uniform(-2, np.log(2 * R), n)))
    r = np.linalg.norm(x - z, axis=1); d = np.linalg.norm(y - z, axis=1); sq = np.linalg.norm(x - y, axis=1) ** 2
    dot = lambda p, r_: np.sum(p * r_, axis=1)
    I = np.arange(0, n, 20)
    W = np.array([wj(sq[i:i + 1], K[i], al[i], 0)[0] for i in I]); W0 = np.array([wj(r[i:i + 1] ** 2, K[i], al[i], 0)[0] for i in I])
    W1 = np.array([wj(r[i:i + 1] ** 2, K[i], al[i], 1)[0] for i in I])
    lin = W1 * (dot(x, y - z)[I] + dot(x, z)[I] * d[I] ** 2 / (2 * R * R))
    w2 = W - W0 - (lin if linear else 0)
    return np.max(np.abs(w2) / (K[I] ** (al[I] + 2) * (1 + K[I] * r[I]) ** (-al[I] - 2) * (1 + d[I]) ** (al[I] + 6)))


sups = [sup_ratio(not control, R) for R in (5., 20., 80., 320.)]
print("(c) largest ratio for R = 5, 20, 80, 320:", " ".join(f"{s:.2f}" for s in sups))
test("(c) ratio stays below 1", max(sups) < 1)
if control:
    print("RESULT part 4, control:", "accepted (this is an error)" if ok else "refused, as it must be"); sys.exit(0 if ok else 1)

err = 0
for q in (9, 30):
    s = q / 2; R = math.sqrt(s); x, wg = leggauss(q + 5)
    err = max(err, max(abs(float(np.sum(wg * (q + 1) * math.comb(q, j) * ((1 + x) / 2) ** (q - j) * ((1 - x) / 2) ** j / 2 * R * x))
                           - R / (s + 1) * (s - j)) for j in range(q + 1)))
test("(a) T(t.y) = R/(s+1) t.S", err < 1e-12)


def rot(z, e_, eps): return z * np.cos(eps) + np.cross(e_, z) * np.sin(eps) + e_ * (e_ @ z) * (1 - np.cos(eps))


def tvec(x, z, K, al, R):
    u = x @ z
    return wj(2 * R * R - 2 * u, K, al, 1) * (x - u * z / R ** 2)


m = big = 0.
for _ in range(200):
    R = rng.uniform(3, 40); K = rng.uniform(1 / R, 1); al = rng.uniform(.5, 2.5)
    x = rng.normal(size=3); x *= R / np.linalg.norm(x)
    z = x + rng.uniform(0, 3 / K) * rng.normal(size=3); z *= R / np.linalg.norm(z); h = 1e-4
    m = max(m, abs(sum((tvec(x, rot(z, e, h), K, al, R) - tvec(x, rot(z, e, -h), K, al, R))[i] / (2 * h) for i, e in enumerate(np.eye(3)))))
    big = max(big, np.linalg.norm(tvec(x, z, K, al, R)))
test("(b) divergence of t vanishes (difference quotients)", m < 1e-3 * big)
test("(d) w_K = erf(Kr)/r for alpha = 1", max(abs(float(wj(np.array(r * r), K, 1.0, 0)) - erf(K * r) / r)
                                               for r in (.1, 1, 5, 40) for K in (.05, .3, 1)) < 1e-13)
x, wg = leggauss(3000); low = 1.
for al in (1.0, 1.5):
    for K in (.1, 1.0):
        f = wj(2 * 400. * (1 - x), K, al, 0); low = min(low, min(float(np.sum(wg * f * Legendre.basis(l)(x))) for l in range(60)))
test("(d) Legendre coefficients of w_K, l < 60, are not below -1e-12", low > -1e-12)


def lam(l, al): return 2 ** (2 - al) * math.pi * math.exp(gammaln(l + al / 2) + gammaln(1 - al / 2) - gammaln(al / 2) - gammaln(l + 2 - al / 2))


t, wt = leggauss(400); err = 0          # substitution 1-x = 2 v^p removes the singularity at x = 1
for al in (.5, 1., 1.5):
    p = 8; v = (1 + t) / 2; X = 1 - 2 * v ** p; f = p * 4 ** (-al / 2) * v ** (p - 1 - p * al / 2)   # f = |x-y|^-al dX/dt
    for l in range(12):
        c = 2 * math.pi * float(np.sum(wt * f * Legendre.basis(l)(X))); err = max(err, abs(c / lam(l, al) - 1))
test("(d) formula (3.9) for the eigenvalues of r^-alpha, l < 12", err < 1e-9)
print("(e) alpha = 1; integrals of K^3 (1+Kr)^-3 divided by K and of K^2 (1+Kr)^-2 divided by 1+log(2KR):"); mx = 0
for R in (20., 200., 2000.):
    r = np.linspace(0, 2 * R, 400001); row = []
    for K in (1 / R ** .5, 1.):
        I = lambda f: float(np.sum((f[1:] * r[1:] + f[:-1] * r[:-1]) / 2) * (r[1] - r[0]) * 2 * math.pi)
        row += [I(K ** 3 * (1 + K * r) ** -3.) / K, I(K ** 2 * (1 + K * r) ** -2.) / (1 + math.log(2 * K * R))]
    mx = max(mx, max(row)); print(f"    R={R:.0f}: " + " ".join(f"{b:.2f}" for b in row))
test("(e) both stay below 2 pi", mx < 2 * math.pi)
t0 = 1 / 3; P = [1.0, t0]
for l in range(1, 20001): P.append(((2 * l + 1) * t0 * P[l] - l * P[l - 1]) / (l + 1))
I = 1 + sum(((P[l - 1] - P[l + 1]) / ((2 * l + 1) * (1 - t0))) ** 2 for l in range(1, 20000)); c = (I - 1) / 2 / math.sqrt(1.5)
print("(f) alpha = 1: energy of the cap over energy of the sphere %.4f, c = %.4f" % (I, c)); test("(f) c rounds to 0.21", 0.205 < c < 0.215)
for g in (1 / 25, 1 / 5):
    print("(g) g = %.2f: K = c N^(-1/5) is allowed for c < %.3f lambda^(-1/5); whole 1/r for lambda N < %.5f"
          % (g, (5 * g * g / (4 * 3.75 ** 2)) ** .2, g * g / (12 * math.sqrt(math.pi))))
def F(y): return sum(y ** (k - 1) * math.exp(.5 * (math.log(k + 1) + gammaln(4 * k + 3) - gammaln(2 * k + 2) - (2 * k + 1) * math.log(2)
                     - 2 * k * math.log(4) - 2 * gammaln(2 * k + 1) + gammaln(4 * k + 2)) - gammaln(2 * k + 1)) for k in range(1, 40))


for g in (1 / 25, 1 / 5):               # smallest N with a positive right side of (1.4) for L = 2, lambda = 1, coefficients of 1/r
    N = 4
    while (lambda y: g - 4 * N * y * y * F(y) ** 2 / (g * math.sqrt(1.5 * (N - 1))))(4 / (1.5 * (N - 1))) <= 0: N += 1
    print("(h) g = %.2f: for L = 2 and lambda = 1 the right side of (1.4) is positive from N = %d on" % (g, N))
print("RESULT part 4:", "all tests passed" if ok else "a test FAILED")
sys.exit(0 if ok else 1)
