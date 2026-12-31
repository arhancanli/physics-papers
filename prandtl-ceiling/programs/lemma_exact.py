#!/usr/bin/env python3
"""Exact check (rational numbers, no floating point) of Lemma 1:  |Hess0 F|^2 - 2|grad F|^2 = (4/d) sum_n [(d-1)n^2-(3d-2)n+l(l+d-2)] |F_n|^2
for the weight exp(-G^2), F = sum of two different Hermite parts n of the same l, so that a cross term would be seen.  d = 2 and 3."""
import sys
from fractions import Fraction as Q
def mom(k):
    if k % 2: return 0
    r = Q(1)
    for i in range(1, k, 2): r *= Q(i, 2)
    return r
def E(p, q):
    t = Q(0)
    for a, x in p.items():
        for b, y in q.items():
            m = Q(1)
            for i, j in zip(a, b):
                m *= mom(i+j)
                if not m: break
            t += x*y*m
    return t
def add(p, q, c=1):
    r = dict(p)
    for k, v in q.items(): r[k] = r.get(k, 0)+c*v
    return {k: v for k, v in r.items() if v}
def mul(p, q):
    r = {}
    for a, x in p.items():
        for b, y in q.items(): k = tuple(i+j for i, j in zip(a, b)); r[k] = r.get(k, 0)+x*y
    return r
def D(p, i): return {k[:i]+(k[i]-1,)+k[i+1:]: v*k[i] for k, v in p.items() if k[i]}
def unit(d, i, e=1): return tuple(e if j == i else 0 for j in range(d))
def part(d, l, n):                      # (Laguerre polynomial of G^2) times Re (x+iy)^l
    re, im = {(0,)*d: Q(1)}, {}
    X, Y = {unit(d, 0): Q(1)}, {unit(d, 1): Q(1)}
    for _ in range(l): re, im = add(mul(re, X), mul(im, Y), -1), add(mul(re, Y), mul(im, X))
    k = (n-l)//2; al = Q(l)+Q(d, 2)-1; s = {unit(d, i, 2): Q(1) for i in range(d)}; c = Q(1); pw = {(0,)*d: Q(1)}; L = {}
    for i in range(k+1): L = add(L, pw, c); pw = mul(pw, s); c = -c*(k-i)/((i+1)*(al+i+1))
    return mul(L, re)
bad = cnt = 0; zero = []; neg = []
for d in (2, 3):
    for l in range(1, 7):
        for n in range(l, 9, 2):
            for n2 in (None, n+2):
                fs = [(n, part(d, l, n))]+([] if n2 is None or n2 > 8 else [(n2, part(d, l, n2))]); F = {}
                for i, (_, f) in enumerate(fs): F = add(F, f, Q(1, i+1))
                H = [[D(D(F, i), j) for j in range(d)] for i in range(d)]; lap = {}
                for i in range(d): lap = add(lap, H[i][i])
                lhs = sum(E(H[i][j], H[i][j]) for i in range(d) for j in range(d))-E(lap, lap)/d-2*sum(E(D(F, i), D(F, i)) for i in range(d))
                rhs = sum(Q(4, d)*((d-1)*k*k-(3*d-2)*k+l*(l+d-2))*E(f, f)*Q(1, i+1)**2 for i, (k, f) in enumerate(fs))
                cnt += 1; bad += lhs != rhs
                if n2 is None and lhs == 0: zero.append((d, l, n))
                if n2 is None and lhs < 0: neg.append((d, l, n))
print('ok ' if not bad else 'BROKEN ', 'identity exact in %d cases (d = 2, 3; l = 1..6; n to 8; with and without a second Hermite part)' % cnt)
print('ok ' if zero == [(2, 2, 2), (3, 2, 2)] else 'BROKEN ', 'zero only for l = n = 2:', zero)
print('ok ' if neg and all(l == 1 for _, l, _ in neg) else 'BROKEN ', '(must fail) l = 1 is negative:', neg)
f = bad or zero != [(2, 2, 2), (3, 2, 2)] or not neg
print('RESULT FAILED' if f else 'RESULT ALL PASSED'); sys.exit(bool(f))
