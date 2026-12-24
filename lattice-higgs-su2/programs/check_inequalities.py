#!/usr/bin/env python3
"""Random tests of the elementary inequalities used in the paper (floating point).

These tests can refute a wrong inequality.  They prove nothing, and they do not touch the probabilistic part of the proofs.
Needs numpy.  A few seconds, below 100 MB.   usage: python3 check_inequalities.py
"""
import itertools
import resource
import sys
import numpy as np

rng = np.random.default_rng(2026)


def rss_mb():
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return r / 2**20 if sys.platform == "darwin" else r / 2**10


def mul(x, y):
    a, b, c, d = np.moveaxis(x, -1, 0)
    e, f, g, h = np.moveaxis(y, -1, 0)
    return np.stack([a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g, a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e], -1)


def inv(x):
    return x * np.array([1.0, -1, -1, -1])


def exp(a):
    r = np.linalg.norm(a, axis=-1, keepdims=True)
    return np.concatenate([np.cos(r), a * np.sinc(r / np.pi)], -1)


def s(w):
    return 1 - w[..., 0]


def box(d, n):
    """bonds (midpoints) and plaquettes (four bond numbers, signs + + - -) of the box {0..n-1}^d"""
    num, mid, pl = {}, [], []
    for x in itertools.product(range(n), repeat=d):
        for i in range(d):
            if x[i] < n - 1:
                num[x, i] = len(mid)
                y = list(x)
                y[i] += 0.5
                mid.append(y)
    for x in itertools.product(range(n), repeat=d):
        for i in range(d):
            for j in range(i + 1, d):
                if x[i] < n - 1 and x[j] < n - 1:
                    xi, xj = list(x), list(x)
                    xi[i] += 1
                    xj[j] += 1
                    pl.append((num[x, i], num[tuple(xi), j], num[tuple(xj), i], num[x, j]))
    return np.array(mid, float), np.array(pl)


# (1) elementary estimates of one bond
r = np.linspace(1e-3, 1, 4001)
assert (1 - np.cos(r) >= 0.45 * r**2).all()
r = np.linspace(1e-3, np.pi - 1e-3, 4001)
assert (2 / r**2 - 2 / np.sin(r)**2 <= 1e-9).all() and (np.cos(r) / np.sin(r) - 1 / r <= 1e-9).all()
print("(1) 1-cos r >= 0.45 r^2 on [0,1]; 2 log(sin r/r) is concave as a radial function on R^3: ok")

# (2) s(product of k <= 3 factors) <= k * sum of s
worst = 0
for k in (1, 2, 3):
    t = rng.random((40000, 3, 1)) * np.pi
    v = rng.normal(size=(40000, 3, 3))
    v /= np.linalg.norm(v, axis=-1, keepdims=True)
    v[:20000] = v[:20000, :1]
    x = exp(v * t)
    x[:, k:] = [1, 0, 0, 0]
    worst = max(worst, (s(mul(mul(x[:, 0], x[:, 1]), x[:, 2])) / s(x[:, :k]).sum(1)).max() / k)
assert worst <= 1 + 1e-9
print("(2) s(product of k factors) / (k sum s): largest value %.4f (must be <= 1)" % worst)

# (3) Lemma on the weighted quadratic form: smallest eigenvalue against -4 sum sinh^2(z_i/2), random sets of bonds and plaquettes
gap = 9.0
for d, n in ((2, 7), (3, 4), (4, 3)):
    mid, pl = box(d, n)
    for trial in range(25):
        z = rng.normal(size=d)
        z *= rng.uniform(0.1, 3) / np.linalg.norm(z)
        f = mid @ z
        f -= f.mean()
        keep = rng.random(len(pl)) < rng.uniform(0.3, 1)
        use = rng.random(len(mid)) < rng.uniform(0.4, 1)
        p = pl[keep]
        D = np.zeros((len(p), len(mid)))
        for q, sg in enumerate((1, 1, -1, -1)):
            D[np.arange(len(p)), p[:, q]] = sg
        A = (D * np.exp(f))[:, use].T @ (D * np.exp(-f))[:, use]
        gap = min(gap, np.linalg.eigvalsh((A + A.T) / 2)[0] + 4 * np.sum(np.sinh(z / 2)**2))
assert gap >= -1e-9
print("(3) weighted form of d*d: smallest margin %.2e (must be >= 0)" % gap)

# (4) the same for the scalar field (Higgs length)
gap = 9.0
for d, n in ((2, 7), (3, 5), (4, 3)):
    S = list(itertools.product(range(n), repeat=d))
    num = {x: k for k, x in enumerate(S)}
    pos = np.array(S, float)
    rows = []
    for x in S:
        for i in range(d):
            if x[i] < n - 1:
                y = list(x)
                y[i] += 1
                rows.append((num[tuple(y)], num[x]))
    for trial in range(25):
        z = rng.normal(size=d)
        z *= rng.uniform(0.1, 3) / np.linalg.norm(z)
        f = pos @ z
        f -= f.mean()
        D = np.zeros((len(rows), len(S)))
        for k, (a, b) in enumerate(rows):
            D[k, a], D[k, b] = 1, -1
        D = D[rng.random(len(rows)) < rng.uniform(0.3, 1)]
        A = (D * np.exp(f)).T @ (D * np.exp(-f))
        gap = min(gap, np.linalg.eigvalsh((A + A.T) / 2)[0] + 4 * np.sum(np.sinh(z / 2)**2))
assert gap >= -1e-9
print("(4) weighted form of the scalar gradient: smallest margin %.2e (must be >= 0)" % gap)

# (5) energy inequality of the large-field lemma: replace the bonds of a ball by 1, fields of all sizes, 30% of the bonds near -1
worst = 9.0
for d, n in ((2, 7), (3, 5)):
    mid, pl = box(d, n)
    c = mid[len(mid) // 2]
    dist = np.abs(mid - c).max(1)
    for trial in range(300 if d == 2 else 100):
        m2 = 10**rng.uniform(-2, 1)
        w = exp(rng.normal(size=(len(mid), 3)) * 10**rng.uniform(-2, 1))
        if trial % 3 == 0:
            w[rng.random(len(mid)) < 0.3] = [-1, 0, 0, 0]
        for rad in (0.1, 0.6, 1.1):
            X = dist <= rad
            Y = (dist <= rad + 1) & ~X
            t = w.copy()
            t[X] = [1, 0, 0, 0]
            p = pl[X[pl].any(1)]
            e = lambda u: s(mul(mul(mul(u[p[:, 0]], u[p[:, 1]]), inv(u[p[:, 2]])), inv(u[p[:, 3]]))).sum()
            diff = m2 * s(w[X]).sum() + e(w) - e(t)
            worst = min(worst, diff - (m2 * s(w[X]).sum() - 6 * (d - 1) * s(w[Y]).sum()))
assert worst >= -1e-9
print("(5) energy inequality: smallest left side minus right side %.4f (must be >= 0)" % worst)

# (6) variable length: s(W) <= 64 u_b/m^2 + 10.5 (rho_y^2-1)^2 with ONE end point y
x, y = (rng.uniform(0, 2, 60000) * rng.choice([0.1, 1, 1.5], 60000) for _ in range(2))
t = rng.uniform(0, 2, 60000)
ub = 0.5 * (x - y)**2 + x * y * t                       # in units of m^2
low = (64 * ub + 10.5 * (y * y - 1)**2 - t).min()
assert low >= 0
print("(6) one-end-point inequality: smallest margin %.4f (must be >= 0)" % low)

# (7) the second derivative of the plaquette energy differs from that of |a1+a2-a3-a4|^2/2 by O(eps)
S4 = np.kron(np.outer([1, 1, -1, -1], [1, 1, -1, -1]), np.eye(3))
F = lambda a: s(mul(mul(exp(a[..., 0, :]), exp(a[..., 1, :])), mul(exp(-a[..., 2, :]), exp(-a[..., 3, :]))))
for eps in (0.2, 0.1, 0.05, 0.02):
    w = 0
    for _ in range(40):
        a = rng.normal(size=(4, 3))
        a *= eps / np.linalg.norm(a, axis=1, keepdims=True)
        h, I = 1e-3, np.eye(12).reshape(12, 4, 3)
        P, M = I[:, None] + I[None], I[:, None] - I[None]
        H = (F(a + h * P) + F(a - h * P) - F(a + h * M) - F(a - h * M)) / (4 * h * h)
        w = max(w, np.abs(np.linalg.eigvalsh(H - S4)).max())
    print("(7) eps %.2f: |second derivative - flat value| / eps = %.2f" % (eps, w / eps))
print("RESULT ok, %.0f MB" % rss_mb())
