"""Table 1: two-centre integrals of two carbon 2p orbitals (STO-3G), symmetrically orthogonalised, bare Coulomb repulsion.  FLOATING POINT.
1/r = (2/sqrt pi) int exp(-u^2 r^2) du makes every integral a product of three two-dimensional Gaussian integrals, which the quadrature gives exactly.   usage: integrals.py"""
import itertools, math
import numpy as np
from ring import peak
AU, EV = 0.529177, 27.2114; al = np.array([2.9412494, .6834831, .2222899]); co = np.array([.15591627, .60768372, .39195739]); N = (2 * al / np.pi)**.75 * 2 * np.sqrt(al) * co
gx, gw = np.polynomial.legendre.leggauss(60); x = (gx + 1) / 2; w = gw / 2; u = x / (1 - x); wu = w / (1 - x)**2 * 2 / np.sqrt(np.pi); hx, hw = np.polynomial.hermite_e.hermegauss(4); hw = hw / hw.sum()
def one(a, b, c, d, A, B, C, D, pol):
    "int int [(x-A)(x-B)(y-C)(y-D)] exp(-a(x-A)^2 - b(x-B)^2 - c(y-C)^2 - d(y-D)^2 - u^2 (x-y)^2) dx dy, the polynomial only if pol"
    p, q = a + b, c + d; P = (a * A + b * B) / p; Q = (c * C + d * D) / q; k = np.exp(-a * b / p * (A - B)**2 - c * d / q * (C - D)**2); u2 = u * u
    m11, m22, m12 = 2 * (p + u2), 2 * (q + u2), -2 * u2; det = m11 * m22 - m12**2; s11, s22, s12 = m22 / det, m11 / det, -m12 / det; f = p * q + u2 * (p + q)
    mx, my = P - u2 * q * (P - Q) / f, Q + u2 * p * (P - Q) / f; e = np.exp(-u2 * p * q * (P - Q)**2 / f) * 2 * np.pi / np.sqrt(det); r = 0
    if not pol: return k * e
    for g_, wg in zip(hx, hw):
        X = mx + np.sqrt(s11) * g_
        for h_, wh in zip(hx, hw): Y = my + s12 / np.sqrt(s11) * g_ + np.sqrt(s22 - s12**2 / s11) * h_; r = r + wg * wh * (X - A) * (X - B) * (Y - C) * (Y - D)
    return k * e * r
def pair(r, kind):
    X = (0., r / AU); E, S = np.zeros((2,) * 4), np.zeros((2, 2))
    for i, j in itertools.product(range(2), repeat=2):
        for a, b in itertools.product(range(3), repeat=2):
            p = al[a] + al[b]; P = (al[a] * X[i] + al[b] * X[j]) / p; S[i, j] += N[a] * N[b] * np.exp(-al[a] * al[b] / p * (X[i] - X[j])**2) * (np.pi / p)**1.5 * (1 / (2 * p) + ((P - X[i]) * (P - X[j]) if kind == "sigma" else 0))
    for q in itertools.product(range(2), repeat=4):
        for a in itertools.product(range(3), repeat=4):
            e = al[list(a)]; E[q] += np.prod(N[list(a)]) * (wu * one(*e, *[X[k] for k in q], kind == "sigma") * one(*e, 0, 0, 0, 0, kind == "pi") * one(*e, 0, 0, 0, 0, False)).sum()
    if kind == "sigma": s = np.array([1., -1.]); S = S * s[:, None] * s; E = np.einsum('ijkl,i,j,k,l->ijkl', E, s, s, s, s)      # the lobes point at each other
    v, V = np.linalg.eigh(S); O = V @ np.diag(v**-.5) @ V.T; G = np.einsum('ijkl,ia,jb,kc,ld->abcd', E, O, O, O, O) * EV; return S[0, 0], S[0, 1], G[0, 0, 0, 0], G[0, 0, 1, 1], G[0, 1, 0, 1], G[0, 0, 0, 1]
a, b, c, d, R = 1.1, .7, .4, .9, 1.7; p, q = a + b, c + d; T = p * q / (p + q) * R * R; exact = 2 * np.pi**2.5 / (p * q * np.sqrt(p + q)) * .5 * math.sqrt(np.pi / T) * math.erf(math.sqrt(T))
mine = lambda f: f * (wu * one(a, b, c, d, 0, 0, R, R, False) * one(a, b, c, d, 0, 0, 0, 0, False)**2).sum(); print("four s functions: quadrature %.10f, closed formula %.10f" % (mine(1), exact)); assert abs(mine(1) / exact - 1) < 1e-9
print("CONTROL same test without the factor 2/sqrt(pi):", "ACCEPTED" if abs(mine(np.sqrt(np.pi) / 2) / exact - 1) < 1e-9 else "refused"); s0 = pair(1.40, "pi")[1]
print("hopping t = 2.4 eV x overlap / (overlap of the pi pair at 1.40 A), an assumption")
for k, rs in (("pi", (1.40, 1.80, 2.20)), ("sigma", (2.20, 1.80, 1.40))):
    for r in rs: n0, S, Uo, V, K, X = pair(r, k); assert abs(n0 - 1) < 1e-6; t = 2.4 * S / s0; print("%-5s %.2f A: overlap %.4f  K %.4f eV  X %+.3f eV  t %.3f eV  K/t^2 %.4f  X/t %+.3f" % (k, r, S, K, X, t, K / t**2, X / t))
print("peak %.0f MB" % peak()); print("RESULT ok")
