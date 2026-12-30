#!/usr/bin/env python3
"""Random phases (Theorem 2, Proposition 4, Section 5), high precision with mpmath.
usage: expansion.py [CONTROL]   CONTROL = weight : a wrong weight is put in; the program must then report a failure (exit code 1)"""
import itertools, sys
import mpmath as mp
mp.mp.dps = 25; bad = 0; control = sys.argv[1] if len(sys.argv) > 1 else ""; half = mp.mpf(1) / 2
def check(name, x, y, tol):
    global bad; ok = abs(x - y) < tol; bad += not ok; print("%s  %s: %s, expected %s" % ("ok    " if ok else "FAILED", name, mp.nstr(x, 13), mp.nstr(y, 13)), flush=True)
def true(name, ok):
    global bad; bad += not ok; print("%s  %s" % ("ok    " if ok else "FAILED", name), flush=True)
P = lambda l, z: mp.re(mp.hyp2f1(half - 1j * l, half + 1j * l, 1, (1 - z) / 2))
nu = lambda l: 2 * mp.pi * l * mp.tanh(mp.pi * l) / mp.cosh(mp.pi * l)
def weight(M, k, l):
    w = mp.mpf(1)
    for j in range(M):
        if j != k: w *= ((j + half) ** 2 + (l * l if control != "weight" else l)) / abs(j * (j + 1) - k * (k + 1))
    return w
def phi(M, k, l, T):
    z = [2 / mp.mpf(t) - 1 for t in T]; B = mp.matrix(M, M); A = mp.matrix(M, M)
    for i in range(M):
        for j in range(M): B[i, j] = mp.legendre(i, z[j]); A[i, j] = P(l, z[j]) if i == k else B[i, j]
    w0 = mp.mpf(1)
    for j in range(M):
        if j != k: w0 *= ((j + half) ** 2 + l * l) / abs(j * (j + 1) - k * (k + 1))
    return (-1) ** k * mp.det(A) / mp.det(B) / w0
def mean(M, stack):
    kinds = list(dict.fromkeys(stack))
    def h(l):
        s = 0
        for k in range(M):
            p = weight(M, k, l)
            for t in kinds: p *= phi(M, k, l, t) ** stack.count(t)
            s += p
        return s * nu(l)
    return mp.quad(h, (0, half, 1, 2, 3.5, 6, 10, 14), maxdegree=5)
for M, T in ((1, (".37",)), (2, (".9", ".2")), (3, (".95", ".5", ".1")), (4, (".9", ".6", ".3", ".15"))): check("Proposition 4, one layer, M = %d" % M, mean(M, [T]), mp.fsum(map(mp.mpf, T)), 1e-9)
r = lambda t: 1 / mp.mpf(t) - 1
f3 = lambda x, y, z: 1 / mp.sqrt((1 + x + y + z) ** 2 + 4 * x * y * z)
check("two layers, M = 1", mean(1, [(".6",), (".3",)]), 1 / (1 + r(".6") + r(".3")), 1e-9)
check("three layers, M = 1", mean(1, [(".6",), (".3",), (".8",)]), f3(r(".6"), r(".3"), r(".8")), 1e-9)
def grid(T, n):                             # own route: product of transfer matrices, independent phases on a grid
    R = [mp.sqrt(1 - mp.mpf(t)) for t in T]; q = [mp.sqrt(mp.mpf(t)) for t in T]; W = [mp.expjpi(2 * mp.mpf(j) / n) for j in range(n)]; s = 0
    for idx in itertools.product(range(n), repeat=len(T) - 1):
        x, y = 1 / q[0], R[0] / q[0]
        for j, i in enumerate(idx): x, y = (x * W[i] + y * R[j + 1]) / q[j + 1], (x * W[i] * R[j + 1] + y) / q[j + 1]
        s += 1 / abs(x) ** 2
    return s / n ** (len(T) - 1)
mp.mp.dps = 16; g4 = grid([".7", ".6", ".7", ".6"], 20); mp.mp.dps = 25
check("four layers, M = 1, against a grid of phases", mean(1, [(".7",), (".6",)] * 2), g4, 1e-6)
e = mp.mpf(10) ** -7; x = mp.mpf(4) / 5
check("two layers (1,0),(1,0), M = 2: 4 - pi^2/3", mean(2, [(1 - e, e)] * 2), 4 - mp.pi ** 2 / 3, 1e-5)
check("two layers (1,0),(x,x), M = 2, x = 0.8", mean(2, [(1 - e, e), (x + e, x - e)]), x * (2 + x * mp.log(x) / (1 - x)), 1e-5)
a, b = (".9", ".4"), (".6", ".1"); g = [mean(2, [a] * (4 - m) + [b] * m) for m in range(5)]; GP = g[0] + g[4]
for m in (1, 2): t = mp.mpf(m) / 4; H = g[0] ** (1 - t) * g[4] ** t + g[0] ** t * g[4] ** (1 - t); true("M = 2, N = 4, %d flipped: %s < bound %s < parallel %s" % (m, mp.nstr(g[m] + g[4 - m], 8), mp.nstr(H, 8), mp.nstr(GP, 8)), g[m] + g[4 - m] < H < GP)
X, Y = (".1", ".09"), (".2", ".004"); p3 = mean(2, [X] * 3) + mean(2, [Y] * 3); f = mean(2, [X, X, Y]) + mean(2, [X, Y, Y])
true("two channels, three fixed layers, order reversed: parallel %s < one flipped %s (%s per cent)" % (mp.nstr(p3, 9), mp.nstr(f, 9), mp.nstr(100 * (p3 / f - 1), 3)), p3 < f)
F0 = lambda v: 1 - v * v / 4 * mp.log(1 + 4 / (v * v)); u, v = mp.mpf("0.05"), mp.mpf("0.2")
true("touching layers u = 0.05, 0.2: parallel %s < antiparallel %s" % (mp.nstr(F0(2 * u) + F0(2 * v), 9), mp.nstr(2 * F0(u + v), 9)), F0(2 * u) + F0(2 * v) < 2 * F0(u + v))
print("EXPANSION TESTS PASSED" if bad == 0 else "EXPANSION TESTS FAILED: %d" % bad); sys.exit(bad > 0)
