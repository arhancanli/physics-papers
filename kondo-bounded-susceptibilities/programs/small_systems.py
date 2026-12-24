"""Exact diagonalisation of small chains (program one; Jordan-Wigner matrices).
 (a) comparison with free electrons, Lemmas 9 and 13 of the paper;  (b) twisted trace inequality, Lemma 4;
 (c) scattering amplitude: G = R + R T R and the bound of Lemma 5.
Kondo: 3 sites and the spin. Anderson: the level d and 3 sites. Floating point."""
import os
import sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import chain, finish, log_free, log_trace, memory

bad = 0


def annihilators(m, tail):
    """m fermion modes in Jordan-Wigner form; tail = dimension of an extra spin factor."""
    a, z = np.array([[0, 1.], [0, 0]]), np.diag([1., -1.])
    out = []
    for i in range(m):
        M = np.eye(1)
        for k in range(m):
            M = np.kron(M, a if k == i else (z if k < i else np.eye(2)))
        out.append(np.kron(M, np.eye(tail)))
    return out


def smallest_twisted_bound(H, W, hops, hop, n, b, tau, L0):
    """min over amplitudes a of exp(-2 F_0(0) + int p dt) with two opposite logarithmic profiles of radius tau/2."""
    best = np.inf
    K = 40
    dt = tau / 2 / K
    for a in (0.5, 1., 2.):
        F = lambda t: a * np.maximum(0, np.log((tau / 2) / np.sqrt(t * t + .3 + np.arange(n) ** 2 / 4.)))
        cost = 0.
        for t in (np.arange(K) + .5) * dt:
            u = (F(t - 1e-5) - F(t + 1e-5)) / 2e-5
            y = np.cosh(np.diff(F(t)) / 2) - 1
            A = W(u) + sum(hop[j] * y[j] * hops[j] for j in range(n - 1))
            cost += 4 * dt * (log_trace(H - A, b) - L0) / b
        best = min(best, np.exp(-2 * F(0.)[0] + cost))
    return best


def green(e, X, z):
    p = np.exp(-(e - e[0]))
    p /= p.sum()
    return (X * X * ((p[:, None] + p[None, :]) / (z + e[:, None] - e[None, :]))).sum()


# ---------------------------------------------------------------- Kondo impurity
rng = np.random.default_rng(5)
n, ef, hop = 3, 0.7, np.array([1.2, .9])
A = annihilators(2 * n, 2)
up, dn = A[:n], A[n:]
one = np.eye(4 ** n)
Sz, Sm = np.kron(one, np.diag([.5, -.5])), np.kron(one, np.array([[0, 0], [1., 0]]))
nu, nd = [x.T @ x for x in up], [x.T @ x for x in dn]
hops = [up[j + 1].T @ up[j] + up[j].T @ up[j + 1] + dn[j + 1].T @ dn[j] + dn[j].T @ dn[j + 1] for j in range(n - 1)]
H0 = -sum(t * x for t, x in zip(hop, hops)) - ef * (sum(nu) + sum(nd))
sz0, sp0 = .5 * (nu[0] - nd[0]), up[0].T @ dn[0]
kondo = lambda J: H0 + J * (Sz @ sz0 + .5 * (Sm.T @ sp0.T + Sm @ sp0))
W = lambda u: u[0] * Sz + .5 * sum(u[j] * (nu[j] - nd[j]) for j in range(n))
P0 = np.zeros((n, n))
P0[0, 0] = 1
print("Kondo impurity, 3 sites, E_F = 0.7, hoppings 1.2, 0.9")
for J in (1., 3., -1.):
    H = kondo(J)
    for b in (3., 8.):
        L0, gap = log_trace(H, b), np.inf
        for k in range(12):
            u = np.sort(rng.random(n))[::-1] * rng.choice([.1, 1., 3.]) if k else np.ones(n)
            left = (log_trace(H - W(u), b) - L0) / b
            right = u[0] / 2 + sum(log_free(chain(hop, ef) + s * J / 4 * P0 - s * np.diag(u) / 2, b)
                                   - log_free(chain(hop, ef) + s * J / 4 * P0, b) for s in (1, -1)) / b
            gap = min(gap, right - left)
        bad += gap < -1e-10
        print("(a) J=%4.1f beta=%g: smallest (frozen - true) = %.3e" % (J, b, gap))
b, H = 8., kondo(2.)
e, U = np.linalg.eigh(H)
M, x = (U.T @ Sm @ U) ** 2, e - e[0]
for tau in (2., 4.):
    val = np.exp(-(b - tau) * x) @ M.T @ np.exp(-tau * x) / np.exp(-b * x).sum()
    bound = smallest_twisted_bound(H, W, hops, hop, n, b, tau, log_trace(H, b))
    bad += bound < val
    print("(b) J=2 beta=8 tau=%g: <S+(tau)S-> = %.4f, twisted bound %.4f" % (tau, val, bound))
for J, field in ((2., 0.), (3., .5)):
    e, U = np.linalg.eigh(b * (kondo(J) - field * Sz))
    for name, c in (("up", up), ("down", dn)):
        X = [U.T @ y @ U for y in c]
        p = np.exp(-(e - e[0]))
        p /= p.sum()
        err = ratio = 0
        for m in range(6):
            z = 1j * np.pi * (2 * m + 1)
            D = (p[:, None] + p[None, :]) / (z + e[:, None] - e[None, :])
            G = b * np.array([[(X[i] * X[j] * D).sum() for j in range(n)] for i in range(n)])
            R = np.linalg.inv(z / b * np.eye(n) - chain(hop, ef))
            T = (G[0, 0] - R[0, 0]) / R[0, 0] ** 2
            err = max(err, abs(G - R - T * np.outer(R[:, 0], R[0, :])).max())
            ratio = max(ratio, abs(T) * abs(R[0, 0].imag) / 2)
        bad += ratio > 1 or err > 1e-9
        print("(c) J=%g field %g, spin %s: identity holds within 1e-9: %s, |T||Im G|/2 <= %.3f" % (J, field, name, err < 1e-9, ratio))
memory()
del A, up, dn, nu, nd, hops, H0, H, M, U, X, Sz, Sm, one, sz0, sp0

# ---------------------------------------------------------------- Anderson impurity: mode 0 is the level d
rng = np.random.default_rng(3)
n, ef = 4, .5
A = annihilators(2 * n, 1)
up, dn = A[:n], A[n:]
nu, nd = [x.T @ x for x in up], [x.T @ x for x in dn]
hops = [up[j + 1].T @ up[j] + dn[j + 1].T @ dn[j] for j in range(n - 1)]
hops = [x + x.T for x in hops]
Sm = dn[0].T @ up[0]


def W(u):
    u = np.append(u[0], u)
    return .5 * sum(u[j] * (nu[j] - nd[j]) for j in range(n))


print("Anderson impurity, level and 3 sites, E_F = 0.5, hoppings 1, 0.9")
for V, ed, Uh in ((.7, -1., 2.), (.4, -2., 3.), (1., .5, 4.)):
    hop = np.array([V, 1., .9])
    diag = np.array([ed] + [-ef] * (n - 1))
    H = -sum(x * y for x, y in zip(hop, hops)) + sum(diag[j] * (nu[j] + nd[j]) for j in range(n)) + Uh * nu[0] @ nd[0]
    h1 = np.diag(diag) - np.diag(hop, 1) - np.diag(hop, -1)
    D0 = np.zeros((n, n))
    D0[0, 0] = Uh
    for b in (3., 10.):
        L0, gap = log_trace(H, b), np.inf
        for k in range(10):
            u = np.sort(rng.random(n - 1))[::-1] * rng.choice([.1, 1., 3.])
            f = np.diag(np.append(u[0], u)) / 2
            right = (log_free(h1 - f, b) - log_free(h1, b) + log_free(h1 + D0 + f, b) - log_free(h1 + D0, b)) / b
            gap = min(gap, right - (log_trace(H - W(u), b) - L0) / b)
        e, X = np.linalg.eigh(b * H)
        c0, c1, err, ratio = X.T @ up[0] @ X, X.T @ up[1] @ X, 0, 0
        for m in range(5):
            z = 1j * np.pi * (2 * m + 1)
            Gd, G1 = b * green(e, c0, z), b * green(e, c1, z)
            R = np.linalg.inv(z / b * np.eye(n - 1) - h1[1:, 1:])[0, 0]
            err = max(err, abs(G1 - R - R * V * V * Gd * R))
            ratio = max(ratio, V * V * abs(Gd) * abs(R.imag))
        x, tau = (e - e[0]) / b, b / 2
        val = np.exp(-(b - tau) * x) @ ((X.T @ Sm @ X) ** 2).T @ np.exp(-tau * x) / np.exp(-b * x).sum()
        bound = smallest_twisted_bound(H, W, hops[1:], hop[1:], n - 1, b, tau, L0)
        bad += gap < -1e-10 or err > 1e-9 or ratio > 1 or bound < val
        print("V=%.1f ed=%4.1f U=%.0f beta=%2g: (a) smallest gap %.2e; (c) |T||Im G| <= %.3f; (b) <S+S->(beta/2) = %.4f, bound %.3f"
              % (V, ed, Uh, b, gap, ratio, val, bound))
finish(bad)
