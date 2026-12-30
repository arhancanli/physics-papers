#!/usr/bin/env python3
"""Tests by simulation (double precision, not part of the proofs): Haar matrices, three-dimensional stacks without any average, fluctuating thicknesses."""
import sys
import numpy as np
rng = np.random.default_rng(20261230); bad = 0
def report(name, ok):
    global bad; bad += not ok; print("%s  %s" % ("ok    " if ok else "FAILED", name), flush=True)
v, w = np.polynomial.legendre.leggauss(400)
def conical(l, z):                          # P_{-1/2+il}(z), Mehler-Dirichlet integral
    eta = np.arccosh(z)
    if eta < 1e-7: return np.ones(len(l))
    x = (v + 1) / 2 * np.sqrt(eta); u = eta - x * x
    return np.cos(np.outer(l, u)) @ (2 * x / np.sqrt(2 * np.sinh((eta + u) / 2) * np.sinh(x * x / 2)) * w / 2 * np.sqrt(eta) * np.sqrt(2) / np.pi)
lam = (np.arange(600) + .5) * .02; dnu = 2 * np.pi * lam * np.tanh(np.pi * lam) / np.cosh(np.pi * lam) * .02
def expansion(M, stack):
    tot = 0
    for k in range(M):
        W = np.ones_like(lam)
        for j in range(M):
            if j != k: W = W * ((j + .5) ** 2 + lam ** 2) / abs(j * (j + 1) - k * (k + 1))
        p = dnu * W
        for T in stack:
            z = 2 / np.array(T) - 1; D = np.array([np.polynomial.legendre.Legendre.basis(i)(z) for i in range(M)]); A = np.repeat(D[None], len(lam), 0); A[:, k, :] = np.array([conical(lam, x) for x in z]).T
            p = p * np.linalg.det(A) / np.linalg.det(D) * (-1) ** k / W
        tot += p.sum()
    return tot
def haar(M, n):
    q, r = np.linalg.qr(rng.normal(size=(n, M, M)) + 1j * rng.normal(size=(n, M, M))); d = np.einsum('nii->ni', r); return q * (d / abs(d))[:, None, :]
def simulate(M, stack, n=100000):
    I = np.eye(M); d = lambda x: np.diag(np.asarray(x)).astype(complex); T = np.array(stack[0]); t = np.repeat(d(np.sqrt(T))[None], n, 0); rp = np.repeat(d(-np.sqrt(1 - T))[None], n, 0)
    for T in stack[1:]:
        T = np.array(T); t2, r2 = np.sqrt(T), np.sqrt(1 - T); U, V = haar(M, n), haar(M, n); K = U @ rp @ V; A = I - K @ d(r2)
        t, rp = t2[None, :, None] * np.linalg.solve(A, U @ t), -d(r2)[None] + t2[None, :, None] * np.linalg.solve(A, K @ d(t2))
    g = (abs(t) ** 2).sum((1, 2)); return g.mean(), g.std() / n ** .5
for M, stack in ((1, [[.3], [.6], [.2], [.7]]), (2, [[.9, .2], [.5, .4], [.7, .1], [.8, .6]]), (3, [[.9, .5, .2], [.8, .3, .1], [.9, .5, .2]])):
    x = expansion(M, stack); m, s = simulate(M, stack); report("Theorem 2, M = %d, N = %d: expansion %.5f, Haar matrices %.5f +- %.5f" % (M, len(stack), x, m, s), abs(x - m) < 4 * s)
n = 400000; kz = (np.arange(n) + .5) / n    # three dimensions, k_F = 1, layers = delta functions of strength u, no average
def stack3(us, ds):
    a, b = np.ones(n, complex), np.zeros(n, complex)
    for i in range(len(us) - 1, -1, -1):
        q = us[i] / (2j * kz); a, b = (1 + -q * -1) * a + q * b, -q * a + (1 - q) * b
        if i: f = np.exp(-1j * kz * ds[i - 1]); a, b = a * f, b / f
    return np.mean(2 * kz / abs(a) ** 2)
u1, u2 = .5, 2.; am = [np.sqrt((u / 2 / kz) ** 2 / (1 + (u / 2 / kz) ** 2)) for u in (u1, u2)]; al = [np.arctanh(x) for x in am]
for N in (3, 4, 7):
    m, h = N - N // 2, N // 2; up = [u1 if i % 2 == 0 else u2 for i in range(N)]; dn = [u2 if i % 2 == 0 else u1 for i in range(N)]
    L = lambda i: np.mean(2 * kz * (1 - am[i] * np.tanh(N * al[i]))); X = lambda i, j: np.mean(2 * kz * (1 - ((am[i] + am[j]) * np.tanh(m * al[i] + h * al[j]) + (am[i] - am[j]) * np.tanh(m * al[i] - h * al[j])) / 2))
    for D in (30, 3000):
        P = stack3([u1] * N, [D] * N) + stack3([u2] * N, [D] * N); A = stack3(up, [D] * N) + stack3(dn, [D] * N); t = (L(0) + L(1), X(0, 1) + X(1, 0))
        txt = "equal spacers, N = %d, k_F D = %d, no average: parallel %.4f, alternating %.4f; limit (Theorem 1) %.4f, %.4f" % (N, D, P, A, *t)
        if D == 3000: report(txt, abs(P - t[0]) < 1.5e-3 and abs(A - t[1]) < 1.5e-3)
        else: print("        " + txt)
d = 3000 * np.sqrt([1, 2, 3]); s = lambda c: stack3([u1 if x == "u" else u2 for x in c], d)
kq, wq = np.polynomial.legendre.leggauss(50); kq = (kq + 1) / 2; wq = wq / 2 * 2 * kq; pa, pb = [np.array([conical(lam, 1 + 2 * (u / 2 / k) ** 2) for k in kq]) for u in (u1, u2)]; I = lambda p, q: np.sum(wq[:, None] * dnu * pa ** p * pb ** q)
report("generic spacers 1 : sqrt2 : sqrt3, N = 4, k_F D = 3000, no average: parallel %.4f (Theorem 3: %.4f), alternating %.4f (%.4f)" % (s("uuuu") + s("dddd"), I(4, 0) + I(0, 4), s("udud") + s("dudu"), 2 * I(2, 2)), abs(s("uuuu") + s("dddd") - I(4, 0) - I(0, 4)) < 1e-3 and abs(s("udud") + s("dudu") - 2 * I(2, 2)) < 1e-3)
def fluct(a, b, N, sg, n=200000):           # common uniform phase, independent normal deviations with spread sg
    th = 2 * np.pi * (np.arange(n) + rng.uniform()) / n; ep = rng.normal(size=(N - 1, n)) * sg
    def T(g):
        A = np.full(n, g[-1], complex); B = np.ones(n, complex); t = 1 - g[-1] ** 2
        for j in range(N - 2, -1, -1): z = np.exp(1j * (th + ep[j])) * A; A, B = g[j] * B + z, B + g[j] * z; t *= 1 - g[j] ** 2
        return t / abs(B) ** 2
    x = T([a] * N) + T([b] * N); y = T([a, b] * (N // 2)) + T([b, a] * (N // 2)); return x.mean() / y.mean() - 1, (x - y).mean(), (x - y).std() / n ** .5
ok = True
for a, b in ((.1, .3), (.35, .7), (.46, .82), (.85, .95)):
    for N in (4, 10):
        row = [fluct(a, b, N, sg) for sg in (0, .1, .3, .6, 1, 2, 3)]; ok &= all(r[1] > 3 * r[2] for r in row); print("        spread 0 .1 .3 .6 1 2 3, a = %.2f b = %.2f N = %2d: excess of the parallel state in per cent " % (a, b, N) + " ".join("%.1f" % (100 * r[0]) for r in row))
report("fluctuating thicknesses: parallel larger in all 56 cases (no proof between the limits)", ok)
print("SIMULATION TESTS PASSED" if bad == 0 else "SIMULATION TESTS FAILED: %d" % bad); sys.exit(bad > 0)
