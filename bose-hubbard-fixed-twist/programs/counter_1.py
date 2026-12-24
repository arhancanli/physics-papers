"""Proposition 2.5, program 1: exact certificates with fractions.
Lower bound for the lowest eigenvalue of one copy: all pivots of H - q (Gaussian elimination, whole space) are positive.
Upper bound for two copies: energy of a stored vector with integer components (counter_vectors.json), computed exactly.
Usage: counter_1.py [control]"""
import json
import os
import sys
from fractions import Fraction as F
CONTROL = len(sys.argv) > 1 and sys.argv[1] == 'control'
vec = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'counter_vectors.json')))


def one_copy(n, bonds, J, V, mu):
    M = [[F(0)] * 2**n for _ in range(2**n)]
    for s in range(2**n):
        o = [s >> i & 1 for i in range(n)]
        M[s][s] = sum(v * o[x] * o[y] for v, (x, y) in zip(V, bonds)) - sum(m * k for m, k in zip(mu, o))
        for j, (x, y) in zip(J, bonds):
            if o[x] != o[y]:
                M[s ^ 1 << x ^ 1 << y][s] -= j
    return M


def positive(M, q):                                           # is M - q positive definite?
    n = len(M)
    A = [[M[i][j] - (q if i == j else 0) for j in range(n)] for i in range(n)]
    for k in range(n):
        if A[k][k] <= 0:
            return False
        for i in range(k + 1, n):
            if A[i][k]:
                f = A[i][k] / A[k][k]
                for j in range(k, n):
                    if A[k][j]:
                        A[i][j] -= f * A[k][j]
    return True


def two_copies(n, bonds, J, V, mu, swap, w):                  # exact energy of w; site x of species a is bit a*n+x; swap[b] = 1: U_b = s
    num, den = F(0), sum(c * c for c in w.values())
    for s, c in w.items():
        o = [s >> i & 1 for i in range(2 * n)]
        num += c * c * (sum(v * (o[x] * o[y] + o[n + x] * o[n + y]) for v, (x, y) in zip(V, bonds)) - sum(m * (o[i] + o[n + i]) for i, m in enumerate(mu)))
        for b, (x, y) in enumerate(bonds):
            for a in (0, 1):
                i, j = a * n + x, (a ^ swap[b]) * n + y
                if o[i] != o[j]:
                    num -= J[b] * c * w.get(s ^ 1 << i ^ 1 << j, 0)
    return num / den


K33 = [(i, 3 + j) for i in range(3) for j in range(3)]
STAR = [(0, 1), (0, 2), (0, 3)]
cases = [('K33 V=10', 6, K33, [F(1)] * 9, [F(10)] * 9, [F(1)] * 6, [1] * 9, F(-401, 100), F(-889, 100)),
         ('star', 4, STAR, [F(1), F(2), F(2)], [F(2), F(4), F(4)], [F(5), F(1), F(2), F(2)], [1, 0, 0], F(-683, 100), F(-1387, 100))]
if CONTROL:
    bad = 0
    for name, n, B, J, V, mu, sw, q, top in cases:
        r = positive(one_copy(n, B, J, V, mu), q + F(2, 100))
        w = {int(k): v for k, v in vec[name].items()}
        e = two_copies(n, B, J, V, mu, [0] * len(B), w)       # the same vector without the exchange of the species
        bad += r + (e < 2 * q)
        print('refuted: %s, lowest value above %s' % (name, q + F(2, 100)) if not r else 'WRONG')
        print('refuted: %s, violation with U = 1 (energy of the vector %.3f, not below %.2f)' % (name, e, 2 * q) if e >= 2 * q else 'WRONG')
    print('RESULT CONTROLS REFUTED' if not bad else 'RESULT FAIL')
    sys.exit(0)
ok = True
for name, n, B, J, V, mu, sw, q, top in cases:
    a = positive(one_copy(n, B, J, V, mu), q)
    e = two_copies(n, B, J, V, mu, sw, {int(k): v for k, v in vec[name].items()})
    good = a and e < top < 2 * q
    ok &= good
    print('%s: one copy > %s: %s; energy of the stored vector for two copies %.6f < %s < %s:' % (name, q, a, e, top, 2 * q), 'ok' if good else 'BAD')
# K33, V infinite, mu = 2: one copy on the configurations without occupied neighbours; five particles on six sites without repulsion
allowed = [s for s in range(64) if not any((s >> x & 1) and (s >> y & 1) for x, y in K33)]
H = one_copy(6, K33, [F(1)] * 9, [F(0)] * 9, [F(2)] * 6)
R = [[H[s][t] for t in allowed] for s in allowed]
low = positive(R, F(-6) - F(1, 10**6)) and R[allowed.index(7)][allowed.index(7)] == -6
five = {63 ^ 1 << i: 1 for i in range(6)}
e5 = sum(H[s][t] for s in five for t in five) / 6
ok &= low and e5 == -13
print('K33 V infinite, mu = 2: one copy = -6 (above -6-10^-6, and -6 is reached): %s; five particles without repulsion: %s < -12:' % (low, e5), 'ok' if low and e5 == -13 else 'BAD')
print('RESULT PASS' if ok else 'RESULT FAIL')
