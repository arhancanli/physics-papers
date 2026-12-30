#!/usr/bin/env python3
"""Exact arithmetic (rational numbers and Gaussian rationals, standard library only).
A  Theorem 1: closed forms for equal spacers and the formula for the gap, against the mean computed by the Yule-Walker equations
B  Proposition 6: closed form for three layers with offsets, and the certificate of its sign (Bernstein coefficients)
C  Section 5: reversal with tuned unequal spacers, N = 5, 6, 8     D  reversal with pinholes     E  Proposition 5: three fixed layers
usage: exact.py [CONTROL]    CONTROL = sign | box | reversal : a false statement is put in; the program must then report a failure (exit code 1)"""
import itertools, random, sys
from fractions import Fraction as F
from math import comb, isqrt
control = sys.argv[1] if len(sys.argv) > 1 else ""
random.seed(20261230); bad = 0
def report(name, ok):
    global bad; bad += not ok; print("%s  %s" % ("ok    " if ok else "FAILED", name), flush=True)

class G:                                   # a + i b with rational a, b
    __slots__ = ("r", "i")
    def __init__(s, r, i=0): s.r = F(r); s.i = F(i)
    def __add__(s, o): return G(s.r + o.r, s.i + o.i)
    def __sub__(s, o): return G(s.r - o.r, s.i - o.i)
    def __mul__(s, o): return G(s.r * o.r - s.i * o.i, s.r * o.i + s.i * o.r)
    def conj(s): return G(s.r, -s.i)
    def norm(s): return s.r * s.r + s.i * s.i
def wall(g, z):                            # numerator A and denominator B of the reflection amplitude f = A/B, polynomials in w
    N = len(g); A = [G(g[-1])] + [G(0)] * (N - 1); B = [G(1)] + [G(0)] * (N - 1)
    for j in range(N - 2, -1, -1):
        wA = [G(0)] + [x * z[j] for x in A[:-1]]; x = G(g[j]); A, B = [x * u + v for u, v in zip(B, wA)], [u + x * v for u, v in zip(B, wA)]
    return A, B
def prodT(g):
    t = F(1)
    for x in g: t *= 1 - x * x
    return t
def mean_stepdown(g, z):                   # mean of prod T / |B|^2 over the common phase: Schur-Cohn step-down recursion
    B = wall(g, z)[1]; t = prodT(g)
    for p in range(len(g) - 1, 0, -1):
        k = B[p]; e = 1 - k.norm(); t /= e; q = G(1 / e); B = [(B[i] - k * B[p - i].conj()) * q for i in range(p)]
    return t
def mean_yule_walker(g):                   # equal spacers: sum_j B_j r_|k-j| = delta_k0, mean of 1/|B|^2 = r_0
    B = [x.r for x in wall(g, [G(1)] * (len(g) - 1))[1]]; n = len(B); M = [[F(0)] * n + [F(int(k == 0))] for k in range(n)]
    for k in range(n):
        for j in range(n): M[k][abs(k - j)] += B[j]
    for i in range(n):
        p = next(k for k in range(i, n) if M[k][i] != 0); M[i], M[p] = M[p], M[i]; c = M[i][i]; M[i] = [x / c for x in M[i]]
        for k in range(n):
            if k != i and M[k][i] != 0: c = M[k][i]; M[k] = [x - c * y for x, y in zip(M[k], M[i])]
    return prodT(g) * M[0][-1]

# A. e(a) = exp(2 artanh a) = (1+a)/(1-a); tanh of half a logarithm is rational
e = lambda a: (1 + a) / (1 - a)
th = lambda x: (x - 1) / (x + 1)
ch = lambda x: (x + 1 / x) / 2
sh = lambda x: (x - 1 / x) / 2
def like(a, N): return 1 - a * th(e(a) ** N)
def alternating(a, b, N):
    n = N // 2; m = N - n; s = -1 if control == "sign" else 1
    return 1 - ((a + b) * th(e(a) ** m * e(b) ** n) + s * (a - b) * th(e(a) ** m / e(b) ** n)) / 2
wrong = wrong_gap = notpos = k = 0
for N in range(2, 13):
    for _ in range(6):
        al, be = [F(random.randint(1, 30), 31) for _ in "ab"]             # alpha/2, beta/2 have these hyperbolic tangents ...
        x, y = e(al), e(be); a, b = th(x * x), th(y * y); k += 1          # ... so exp(alpha) = x, exp(beta) = y are rational too
        g1 = [a] * N; g2 = [b] * N; g3 = [a if i % 2 == 0 else b for i in range(N)]; g4 = [b if i % 2 == 0 else a for i in range(N)]
        v = [mean_yule_walker(g) for g in (g1, g2, g3, g4)]
        wrong += v != [like(a, N), like(b, N), alternating(a, b, N), alternating(b, a, N)]
        S, D = (x * y) ** N, (x / y) ** N; c1, c2 = (F(1), F(1)) if N % 2 == 0 else (ch(x / y), ch(x * y)); q = 1 / (ch(S) + ch(D))
        gap = (a + b) * sh(S) * (1 / (ch(S) + c1) - q) + (a - b) * sh(D) * (1 / (ch(D) + c2) - q)
        wrong_gap += gap != v[0] + v[1] - v[2] - v[3]; notpos += a != b and gap <= 0
report("A closed forms (like layers, alternating layers), %d pairs (a,b), N = 2..12: %d wrong" % (k, wrong), wrong == 0)
report("A formula for the gap: %d wrong, %d not positive" % (wrong_gap, notpos), wrong_gap == 0 and notpos == 0)

# B. three layers with amplitudes r1, r2, r3 and phases w, w*z (z = offset)
def unit(t): return G((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t))
w = 0
for _ in range(60):
    r = [F(random.randint(0, 40), 41) for _ in range(3)]; z = unit(F(random.randint(-30, 30), 11)); T = [1 - x * x for x in r]; u = 1 - (r[0] * r[2]) ** 2
    m = G(r[0] * T[2]) + G(r[2] * T[0]) * z; w += mean_stepdown(r, [G(1), z]) != T[0] * T[1] * T[2] * u / (u * u - r[1] ** 2 * m.norm())
report("B closed form for three layers with an offset, 60 cases: %d wrong" % w, w == 0)
def mul(p, q):
    o = {}
    for x, u in p.items():
        for y, v in q.items(): z = (x[0] + y[0], x[1] + y[1], x[2] + y[2]); o[z] = o.get(z, 0) + u * v
    return {z: v for z, v in o.items() if v}
swap = lambda p: {(j, i, k): v for (i, j, k), v in p.items()}
top = -6 if control == "box" else -4       # kappa = 4 t with t = cos^2(offset/2) in [0,1]; the control uses kappa up to 6
sq = {(0, 0, 0): F(1), (1, 0, 0): F(2), (2, 0, 0): F(1)}
f1 = {(0, 0, 0): F(1), (2, 0, 0): F(-1)}; f2 = {**sq, (1, 0, 1): F(top)}; f3 = {**sq, (2, 0, 1): F(top)}; f4 = {**sq, (1, 1, 1): F(top)}
N1 = mul(mul(f1, f2), mul(swap(f3), swap(f4))); N2 = swap(N1); D = {z: N1.get(z, 0) - N2.get(z, 0) for z in set(N1) | set(N2)}; D = {z: v for z, v in D.items() if v}
Q = {}
for (i, j, k), v in D.items():             # divide the antisymmetric polynomial by (q - p)
    if i < j:
        for s in range(j - i): z = (i + s, j - 1 - s, k); Q[z] = Q.get(z, 0) + v
Q = {z: v for z, v in Q.items() if v}
report("B division by (q-p) is exact", mul(Q, {(0, 1, 0): F(1), (1, 0, 0): F(-1)}) == D)
dg = [max(z[i] for z in Q) for i in range(3)]; bc = {}
for idx in itertools.product(*[range(d + 1) for d in dg]):
    bc[idx] = sum((v * F(comb(idx[0], z[0]) * comb(idx[1], z[1]) * comb(idx[2], z[2]), comb(dg[0], z[0]) * comb(dg[1], z[1]) * comb(dg[2], z[2])) for z, v in Q.items() if all(z[i] <= idx[i] for i in range(3))), F(0))
report("B Bernstein coefficients on [0,1]^3, degrees %s: %d, smallest %s" % (dg, len(bc), min(bc.values())), min(bc.values()) >= 0)
faces = [c for r_ in range(1, 4) for c in itertools.combinations([(0, 0), (1, 0), (2, 0), (2, dg[2])], r_) if len({x[0] for x in c}) == len(c)]
report("B strict sign for p, q < 1: a positive coefficient on each of the %d faces with p = 0, q = 0, t = 0 or t = 1" % len(faces), all(max(v for i, v in bc.items() if all(i[x] == y for x, y in c)) > 0 for c in faces))

# C. N layers, N - 1 unequal spacers: tangents of half the offsets
for a, b, tangents in ((F(45, 56), F(31, 35), ((13, 22), (13, 25), (-25, 6), (0, 1), (-1, 16))), (F(49, 53), F(53, 56), ((11, 18), (52, 17), (4, 7), (11, 24))),
                       (F(5, 6), F(3, 4), ((923, 20), (38, 23), (367, 25), (-3, 2), (1, 16), (14, 23), (1, 25)))):
    z = [unit(F(*t)) for t in tangents]; N = len(z) + 1
    if control == "reversal": z = [G(1)] * (N - 1)
    P = mean_stepdown([a] * N, z) + mean_stepdown([b] * N, z); X = mean_stepdown(([a, b] * N)[:N], z) + mean_stepdown(([b, a] * N)[:N], z)
    report("C tuned unequal spacers, N = %d, a = %s, b = %s: parallel %.8f < alternating %.8f" % (N, a, b, P, X), P < X)
# D. N = 3, one channel, random phases: 1/sqrt((1+r1+r2+r3)^2+4 r1 r2 r3), bounded by integer square roots
def bounds(u): S = 10 ** 30; r = isqrt(u.numerator * S * S // u.denominator); return F(S, r + 1), F(S, r)
def mean3(*laws):
    lo = hi = F(0)
    for (p1, x), (p2, y), (p3, s) in itertools.product(*laws): l, h = bounds((1 + x + y + s) ** 2 + 4 * x * y * s); lo += p1 * p2 * p3 * l; hi += p1 * p2 * p3 * h
    return lo, hi
A = [(F(1), F(1500))]; B = [(F(99, 100), F(3000)), (F(1, 100), F(0))]; hi = mean3(A, A, A)[1] + mean3(B, B, B)[1]; lo = mean3(A, A, B)[0] + mean3(A, B, B)[0]
report("D pinholes, N = 3: parallel <= %.6e < %.6e <= one flipped" % (hi, lo), hi < lo)
# E. identities and inequality behind Proposition 5
w = 0
for _ in range(3000):
    x, y = random.randint(0, 10 ** 6), random.randint(0, 10 ** 6); p, q = 1 + 4 * x, 1 + 4 * y; c = p * p + 2 * p
    w += (1 + 2 * x + y) ** 2 + 4 * x * x * y != (1 + y) * (y + (1 + 2 * x) ** 2); w += (q + 3) * (c + q) ** 3 < (p + 3) ** 4 * p * p * q; w += q * (c + q) + 3 * q * (q + 3) - (q + 3) * (c + q) != 3 * (q - p) * (q + p + 2)
report("E three fixed layers: identities and inequality for 3000 pairs, %d wrong" % w, w == 0)
print("EXACT TESTS PASSED" if bad == 0 else "EXACT TESTS FAILED: %d" % bad); sys.exit(bad > 0)
