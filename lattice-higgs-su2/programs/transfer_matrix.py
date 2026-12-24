#!/usr/bin/env python3
"""Masses of the smallest possible system from its transfer matrix, without random numbers (floating point).

d = 2, space = ONE site with periodic closure, time infinite.  At each time there is one bond in space; the relative rotation on the
bond in time direction is integrated in closed form.  Sector l = 0: scalars (Higgs channel), l = 1: triplets (vector channel).
The tree-level masses are those of the infinite lattice: 4 sinh^2(M/2) = m^2 and 4 sinh^2(M/2) = 8 lam/m^2.
This is a finite system in space; it illustrates the size of the corrections and says nothing about large volumes.
Needs numpy.  A few seconds, below 100 MB.   usage: python3 transfer_matrix.py
"""
import resource
import sys
import numpy as np
from numpy.polynomial.legendre import leggauss


def rss_mb():
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return r / 2**20 if sys.platform == "darwin" else r / 2**10


def grid(n, a, b):
    x, w = leggauss(n)
    return 0.5 * (b - a) * x + 0.5 * (b + a), 0.5 * (b - a) * w


def tree(m2):
    return 2 * np.arcsinh(np.sqrt(m2) / 2)


def angular(u):
    """averages over the sphere of exp(-u(1-x)) and x exp(-u(1-x)), x = cosine of the angle"""
    e = np.exp(-2 * u)
    v = np.maximum(u, 1e-300)
    return np.where(u > 1e-6, (1 - e) / (2 * v), 1.0), np.where(u > 1e-3, (1 + e) / (2 * v) - (1 - e) / (2 * v**2), u / 3)


def top(K):
    v, old = np.ones(len(K)), 0
    for _ in range(4000):
        u = K @ v
        n = np.linalg.norm(u)
        v = u / n
        if abs(n / old - 1) < 1e-14 if old else False:
            break
        old = n
    return n


def fixed_length(beta, m2, n):
    r, w = grid(n, 0, min(np.pi, 14 / np.sqrt(beta * min(1, np.sqrt(m2)))))
    k0, k1 = angular(beta * np.outer(np.sin(r), np.sin(r)))
    base = np.exp(-beta * (1 - np.cos(r[:, None] - r)) - 0.5 * beta * m2 * (2 - np.cos(r)[:, None] - np.cos(r)))
    J = base * np.sqrt(np.outer(w, w)) * np.outer(np.sin(r), np.sin(r))
    t, wt = grid(600, 0, min(np.pi, 14 / np.sqrt(beta * m2)))
    f = np.exp(-beta * m2 * (1 - np.cos(t))) * np.sin(t)**2 * wt
    c1 = (f * (1 + 2 * np.cos(2 * t)) / 3).sum() / f.sum()
    return -np.log(c1 * top(k1 * J) / top(k0 * J))


def eig(app, shape, k):
    V = np.linalg.qr(np.random.default_rng(1).normal(size=(shape[0] * shape[1], k + 2)))[0]
    old = None
    for i in range(6000):
        U = np.stack([app(V[:, j].reshape(shape)).ravel() for j in range(V.shape[1])], 1)
        if i % 10 == 9:
            ev = np.linalg.eigvalsh((V.T @ U + U.T @ V) / 2)[::-1][:k]
            if old is not None and np.abs(ev / old - 1).max() < 1e-11:
                return ev
            old = ev
        V = np.linalg.qr(U)[0]
    raise SystemExit("no convergence")


def quartic(beta, m2, lam, nr, nh):
    M2 = 8 * lam / m2
    r, w = grid(nr, 0, min(np.pi, 9 / np.sqrt(beta * min(1, np.sqrt(m2)))))
    sh = 9 / np.sqrt(beta * m2 * np.sqrt(M2) * max(1, np.sqrt(M2) / 2))
    h, v = grid(nh, max(0.0, 1 - sh), 1 + sh)
    k0, k1 = angular(beta * np.outer(np.sin(r), np.sin(r)))
    base = np.exp(-beta * (1 - np.cos(r[:, None] - r)))
    kap = beta * m2 * np.outer(h, h)
    c0, c1 = np.zeros_like(kap), np.zeros_like(kap)
    for a, b in zip(*grid(300, 0, min(np.pi, 12 / np.sqrt(max(kap.min(), 1e-9))))):
        f = np.exp(-kap * (1 - np.cos(a))) * np.sin(a)**2 * b
        c0 += f
        c1 += f * (1 + 2 * np.cos(2 * a)) / 3
    G = np.exp(-0.5 * beta * m2 * (h[:, None] - h)**2)
    D = np.sqrt(v[:, None] * w * h[:, None]**3) * np.sin(r) * np.exp(
        -0.5 * beta * (lam * (h[:, None]**2 - 1)**2 + m2 * h[:, None]**2 * (1 - np.cos(r))))
    app = lambda A, B: (lambda X: D * (A @ (D * X) @ B))
    e0 = eig(app(c0 * G, base * k0), (nh, nr), 2)
    e1 = eig(app(c1 * G, base * k1), (nh, nr), 1)
    return -np.log(e1[0] / e0[0]), -np.log(e0[1] / e0[0])


print("fixed length")
for m2 in (4.0, 1.0, 0.25, 0.0625):
    for beta in (8, 32, 128, 512, 2048, 8192):
        a, b = fixed_length(beta, m2, 200), fixed_length(beta, m2, 280)
        assert abs(a - b) < 1e-6 * max(1, a)
        print(f"m^2 {m2:<7} beta {beta:<5} M_W {b:.6f}  tree {tree(m2):.6f}  beta m^2 (M_W - M_0) {beta*m2*(b-tree(m2)):+.3f}")
print("variable length, quartic potential, m = 1")
for lam in (0.25, 0.05):
    for beta in (16, 64, 256, 1024):
        a, b = quartic(beta, 1.0, lam, 70, 60), quartic(beta, 1.0, lam, 85, 75)
        assert max(abs(a[0] - b[0]), abs(a[1] - b[1])) < 1e-5
        print(f"lam {lam:<5} beta {beta:<5} M_W {b[0]:.5f} (tree {tree(1.0):.5f})   M_H {b[1]:.5f} (tree {tree(8*lam):.5f})")
print("RESULT ok, %.0f MB" % rss_mb())
