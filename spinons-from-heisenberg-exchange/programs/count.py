#!/usr/bin/env python3
"""Number of spins per cell, section 6 of the paper, counted in two ways. n = letters of a string, k = swaps among them.
"limit" is the largest number of letters that goes to the step of order four: 4 in the paper, 3 in target_kagome.py."""
from math import comb
from functools import lru_cache
def cost(limit):
    @lru_cache(None)
    def f(n, k):                                # (mediators of the halvings, strings that need the gadget of order four)
        if k >= 2 or n > limit:
            ka, kb = (k + 1) // 2, k // 2; na = (n + 1) // 2; nb = n - na
            if nb < kb: na, nb = n - kb, kb
            x, y = f(1 + na, ka), f(1 + nb, kb); return 1 + x[0] + y[0], x[1] + y[1]
        return (0, 1) if n >= 3 or (k == 1 and n >= 2) else (0, 0)
    return f
for limit in (3, 4):
    f = cost(limit); med = 1; s3 = 20              # one mediator of Step 1; 2 triangles x (3 pairs x 3 strings with a swap + ZZZ)
    jobs = [((7, 0), 1)] + [((1 + z + (6 + legs) // 2 - 1, (6 + legs) // 2 - 1), comb(6, legs) * comb(5, z)) for legs in (0, 2, 4, 6) for z in range(6)]
    for (n, k), mult in jobs: a, b = f(n, k); med += mult * a; s3 += mult * b
    q = 3 + med + 4 * s3; print("strings up to %d letters go to order four: halving mediators %d, order-four strings %d, qubits %d, spins per cell %d" % (limit, med, s3, q, 3 + 4 * q))
# ESTIMATE of section 11: flip term without swaps, strong triangle terms (needs an extension of the quoted theorem)
f = cost(4); g = lambda n: f(n, 0)[0] + 4 * f(n, 0)[1]
tri = 2 * (9 + 1) * 4; w = 10 * 4; plaq = 1 + g(7) + 10 * g(4); q = 3 + tri + w + plaq
print("ESTIMATE, plaquette X^6 with sign, strong triangles: triangles %d, weight %d, plaquette %d mediators, qubits %d, spins %d" % (tri, w, plaq, q, 3 + 4 * q))
# second way: every string written out as a set of letters, halved explicitly, counted as different strings
from itertools import product, combinations
def explicit(limit):
    todo = {frozenset([("m", 0)] + [("x", i) for i in range(6)])}
    for legs in product((0, 1), repeat=6):
        if sum(legs) % 2: continue
        cyc = []                                                       # e_0, (leg 0), e_1, (leg 1), ...
        for i in range(6): cyc += [("e", i)] + ([("l", i)] if legs[i] else [])
        m = len(cyc); sw = [("P", frozenset((cyc[i], cyc[m - i]))) for i in range(1, m // 2)]
        for r in range(6):
            for Z in combinations(range(5), r): todo.add(frozenset([("m", 0)] + [("z", i) for i in Z] + sw))
    start = len(todo); med = 1; fourth = set(); rounds = 0
    while todo:
        new = set(); split = False
        for s in todo:
            P = sorted((x for x in s if x[0] == "P"), key=str); Q = sorted((x for x in s if x[0] != "P"), key=str); n, k = len(s), len(P)
            if k >= 2 or n > limit:
                split = True; med += 1; a = ("m", med); ka = (k + 1) // 2; qa = max(0, min(len(Q), (n + 1) // 2 - ka))
                new |= {frozenset([a] + P[:ka] + Q[:qa]), frozenset([a] + P[ka:] + Q[qa:])}
            elif n >= 3 or (k == 1 and n == 2): fourth.add(s)
        rounds += split; todo = new
    return start, med, len(fourth) + 20, rounds
for limit in (3, 4):
    start, med, s4, r = explicit(limit); q = 3 + med + 4 * s4
    print("written out, limit %d: %d strings after the step of order two, %d rounds of halving, mediators %d, order-four strings %d, qubits %d, spins per cell %d" % (limit, start, r, med, s4, q, 3 + 4 * q))
