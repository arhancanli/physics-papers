#!/usr/bin/env python3
"""Part 1: exact rational checks of the finite statements used in Sections 3 and 4 of the paper.

No floating point enters a test.  The Laughlin state for N = 3, 4, 5 is taken from the expanded cubed Vandermonde
product, the interaction from the closed row formula, the density of top degree from (z0 d/dz1)^l.
usage: part1_exact.py             all tests; exit code 0 if every test passes
       part1_exact.py --control   one coefficient of the N = 4 state is damaged; the tests must fail (exit code 1)
"""
import sys
from fractions import Fraction as Fr
from math import comb, factorial, isqrt

ok = True


def test(name, cond):
    global ok
    ok &= bool(cond)
    print(("PASS " if cond else "FAIL ") + name)


def laughlin(N):
    P = {(0,) * N: 1}
    for i in range(N):
        for j in range(i + 1, N):
            for _ in range(3):
                Q = {}
                for k, v in P.items():
                    for t, sg in ((i, 1), (j, -1)):
                        kk = list(k); kk[t] += 1; kk = tuple(kk)
                        Q[kk] = Q.get(kk, 0) + sg * v
                P = {k: v for k, v in Q.items() if v}
    return {k: v for k, v in P.items() if all(k[i] < k[i + 1] for i in range(N - 1))}


def norm2(d, q):
    s = Fr(0)
    for J, v in d.items():
        p = 1
        for j in J: p *= comb(q, j)
        s += Fr(v) * Fr(v) / p
    return s


def raise_l(d, l):
    """sum_i (z0 d/dz1)^l on an antisymmetric coefficient table."""
    out = {}
    for J, v in d.items():
        for i, j in enumerate(J):
            if j < l or j - l in J: continue
            K = list(J); K[i] = j - l
            inv = sum(1 for a in range(len(K)) for b in range(a + 1, len(K)) if K[a] > K[b])
            S = tuple(sorted(K))
            out[S] = out.get(S, 0) + (-1) ** inv * (factorial(j) // factorial(j - l)) * v
    return {k: v for k, v in out.items() if v}


def pair_weight(d, q, coef, Z, total):
    """|B(v) psi|^2 for v = sum_{i<j, i+j=total} coef(i,j) sqrt(C_i C_j/Z) e_i ^ e_j, C_i = binom(q,i)."""
    acc = {}
    for J, v in d.items():
        for a in range(len(J)):
            for b in range(a + 1, len(J)):
                if J[a] + J[b] != total: continue
                rest = J[:a] + J[a + 1:b] + J[b + 1:]
                acc[rest] = acc.get(rest, Fr(0)) + (-1) ** (a + b - 1) * coef(J[a], J[b]) * v
    s = Fr(0)
    for K, v in acc.items():
        p = 1
        for j in K: p *= comb(q, j)
        s += v * v / p
    return s / Z


def energy(d, q):
    return sum(pair_weight(d, q, lambda i, j: Fr(j - i), Fr(b * (2 * q - b), 2 * (2 * q - 1)) * comb(2 * q, b), b)
               for b in range(1, 2 * q))


def a(n): return Fr(4 ** n * factorial(n) ** 2, factorial(2 * n + 1))


def odd_fact(n):
    r = 1
    while n > 1: r *= n; n -= 2
    return r


def sqrt_up(x, dig=10 ** 12): return Fr(isqrt(x.numerator * dig * dig // x.denominator + 1) + 1, dig)


def F_up(y, K=40):
    """rational upper bound of F(y), 0 <= y <= 1; the tail is bounded by the last term (ratio of squares < 1/4)."""
    term = lambda k: Fr(y) ** (k - 1) * sqrt_up(Fr((k + 1) * odd_fact(4 * k + 1)) / a(2 * k)) / factorial(2 * k)
    r2 = Fr(K + 2, K + 1) * (4 * K + 3) * (4 * K + 5) * (a(2 * K) / a(2 * K + 2)) / Fr(((2 * K + 1) * (2 * K + 2)) ** 2)
    assert r2 < Fr(1, 4)
    return sum(term(k) for k in range(1, K + 1)) + term(K)


def p_l(q, l): return Fr(factorial(q) * factorial(q + 1), factorial(q + l + 1) * factorial(q - l))


def state_tests(N, damaged=False):
    q = 3 * (N - 1); d = laughlin(N)
    if damaged:
        k = sorted(d)[len(d) // 2]; d[k] *= 2
    n0 = norm2(d, q)
    test(f"N={N} q={q}: H Omega = 0", energy(d, q) == 0)
    test(f"N={N}: S_+ Omega = 0", not raise_l(d, 1))
    nu = Fr(N, q + 1); worst = Fr(0)
    for m in range(1, q + 1, 2):
        Z = sum(Fr(comb(m, i) ** 2, comb(q, i) * comb(q, m - i)) for i in range((m + 1) // 2))
        w = pair_weight(d, q, lambda i, j: Fr((-1) ** i * comb(m, i), comb(q, i) * comb(q, j)), Z, m) / n0
        worst = max(worst, w / (Fr(m + 1, 2) * nu))
    test(f"N={N}: Lemma 4.1, w_m <= (m+1) nu/2 in every channel (largest ratio {float(worst):.5f})", worst <= 1)
    good1 = good2 = good3 = True; rows = []
    for l in range(2, q + 1):
        x = raise_l(d, l)
        gam2 = Fr(4 ** l) / a(l) * Fr(factorial(q + 1), factorial(q + l + 1)) ** 2   # 4 pi |gamma_l|^2
        S = gam2 * energy(x, q) / n0 if x else Fr(0)                                  # 4 pi S_l/(2l+1)
        A = gam2 * norm2(x, q) / n0 if x else Fr(0)                                   # 4 pi |rho_l Omega|^2/(2l+1)
        y = Fr(2 * l * l, q)
        if y <= 1: good1 &= S <= 8 * N * y * y * F1 * F1
        good2 &= S <= 4 * (2 * q - 1) * p_l(q, l)
        tr = sum(Fr(factorial(j), factorial(j - l)) * Fr(factorial(q - j + l), factorial(q - j)) for j in range(l, q + 1))
        good3 &= gam2 * tr / (q + 1) == p_l(q, l)
        if l <= 4: rows.append(f"l={l}: {float(S / (N * y * y)):.5f} {float(A / (N * y * y)):.5f}")
    test(f"N={N}: (4.3) S_l <= (2l+1)/(4 pi) 8 N y^2 F(y)^2 for y <= 1", good1)
    test(f"N={N}: Lemma 4.3, S_l <= 4 (2q-1) tau_l for 2 <= l <= q", good2)
    test(f"N={N}: (3.8) closed form of tau_l", good3)
    print("   4 pi S_l/((2l+1) N y^2) and 4 pi |rho_l Omega|^2/((2l+1) N y^2): " + "; ".join(rows))


F1 = F_up(1)
if "--control" in sys.argv:
    state_tests(4, damaged=True)
    print("RESULT part 1, control:", "accepted (this is an error)" if ok else "refused, as it must be")
    sys.exit(0 if ok else 1)
test("F(1) <= 9.77 (rational upper bound %.6f)" % float(F1), F1 <= Fr(977, 100))
test("F(0+) = 15/4", Fr(30) / a(2) / 4 == Fr(225, 16))
test("A^l + B^l in powers of A+B and A-B, l <= 8",
     all(Fr(2) ** (1 - l) * sum(comb(l, 2 * k) * (A + B) ** (l - 2 * k) * (A - B) ** (2 * k) for k in range(l // 2 + 1))
         == A ** l + B ** l for l in range(1, 9) for A, B in ((3, 5), (2, -7), (11, 4))))
test("a_{l-2k}/a_l <= 1/a_{2k}, l < 40", all(a(l - 2 * k) / a(l) <= 1 / a(2 * k) for l in range(40) for k in range(l // 2 + 1)))
bad = 0
for J2 in range(1, 25):
    for n in range(J2 + 1):
        t = 0
        for i in range(J2 + 1):
            p = 1
            for r in range(n): p *= (J2 - i - r) * (i + r + 1)
            t += p
        bad += t != factorial(n) ** 2 * comb(J2 + n + 1, 2 * n + 1)
test("Tr J_-^n J_+^n = n!^2 binom(2J+n+1, 2n+1), 2J < 25", bad == 0)
for N in (3, 4, 5): state_tests(N)
print("RESULT part 1:", "all tests passed" if ok else "a test FAILED")
sys.exit(0 if ok else 1)
