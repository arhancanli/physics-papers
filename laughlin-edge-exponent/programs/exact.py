"""Occupation numbers n_l of the Laughlin state prod(z_i-z_j)^m with N+1 particles, in exact rational numbers, in two ways.
Way A: recursion in the root partition (Jack polynomial with parameter -2 for m = 2; its antisymmetric form for m = 3).
Way B: repeated multiplication with the Vandermonde determinant; it shares no function with way A except the final sum over the expansion.
Prints a_j = (n_{k-j}/n_k) prod_{i<j}(1-i/k), k = mN, against B_j = binom(m+j-1,j). Controls that must fail are marked CONTROL."""
import sys, itertools, resource
from fractions import Fraction as Q
from math import comb, factorial as f
def sort(t):                     # decreasing order and sign of the permutation
    t = list(t); s = 1
    for i in range(1, len(t)):
        j = i
        while j and t[j-1] < t[j]: t[j-1], t[j] = t[j], t[j-1]; s = -s; j -= 1
    return s, tuple(t)
def way_a(n, m):
    anti = m == 3; ia = Q(-1, 2); root = tuple(m*(n-1-i) for i in range(n)); seen = {root}; stack = [root]
    while stack:                 # all partitions obtained by squeezing the root partition
        p = stack.pop()
        for i in range(n):
            for j in range(i+1, n):
                if p[i]-p[j] >= 2:
                    q = list(p); q[i] -= 1; q[j] += 1; q = sort(q)[1]
                    if anti and len(set(q)) < n: continue
                    if q not in seen: seen.add(q); stack.append(q)
    if anti: e = lambda p: sum(l*(l+2*(i+1)*(1-ia)) for i, l in enumerate(p)); pre = 2*(ia-1)
    else: e = lambda p: sum(l*(l-2*(i+1)*ia) for i, l in enumerate(p)); pre = 2*ia
    c = {root: 1}; r = e(root)
    for lam in sorted(seen, reverse=True)[1:]:
        s = 0
        for i in range(n):
            for j in range(i+1, n):
                for t in range(1, lam[j]+1):
                    q = list(lam); q[i] += t; q[j] -= t; g, q = sort(q); v = c.get(q)
                    if v: s += (lam[i]-lam[j])*g*v if anti else (lam[i]-lam[j]+2*t)*v
        x = Q(pre*s)/(r-e(lam)); assert x.denominator == 1; c[lam] = int(x)
    return c
def parts(n, tot, mx, strict):
    if n == 0:
        if tot == 0: yield ()
        return
    for a in range(min(mx, tot), -1, -1):
        if a*n < tot: break
        for r in parts(n-1, tot-a, a-1 if strict else a, strict): yield (a,)+r
def way_b(n, m):
    d = tuple(range(n-1, -1, -1)); perms = [(sort(p)[0], p) for p in itertools.permutations(d)]; cur = {d: 1}; anti = True
    for mm in range(2, m+1):
        new = {}
        for lam in parts(n, mm*n*(n-1)//2, mm*(n-1), mm % 2 == 1):
            c = 0
            for s, p in perms:
                q = [a-b for a, b in zip(lam, p)]
                if min(q) < 0: continue
                g, q = sort(q); v = cur.get(q)
                if v and not (anti and len(set(q)) < n): c += s*v*(g if anti else 1)
            if c: new[lam] = c
        cur = new; anti = mm % 2 == 1
    return cur
def occ(c, n, k):                # the squared norm of z^l is pi l!; a multiset has n!/prod(mult!) orderings
    w = [0]*(k+1); z = 0
    for lam, v in c.items():
        x = v*v*f(n)
        for l in lam: x *= f(l)
        for l in set(lam): x //= f(lam.count(l))
        z += x
        for l in lam: w[l] += x
    return [Q(x, z) for x in w]
def rules(o, n, m): return o[-2] == m*o[-1] and sum(o) == n and sum(l*x for l, x in enumerate(o)) == Q(m*n*(n-1), 2)
# only the rule n_(k-1) = m n_k tests the expansion; the two sum rules hold for every homogeneous (anti)symmetric polynomial and test the bookkeeping
bad = 0
for m, top, two in ((1, 7, 7), (2, 9, 7), (3, 9, 7)):
    prev = None
    for n in range(2, top+1):
        N = n-1; k = m*N
        if m == 1: o = occ(way_b(n, 1), n, k); same = o == [1]*n
        else:
            c = way_a(n, m); o = occ(c, n, k); same = o == occ(way_b(n, m), n, k) if n <= two else None
        a = []; p = Q(1)
        for j in range(k+1): a.append(o[k-j]/o[k]*p); p *= 1-Q(j, k)
        B = [comb(m+j-1, j) for j in range(k+1)]
        ok = rules(o, n, m) and same is not False; bad += not ok
        below = all(o[k-j] <= B[j]*o[k] for j in range(k+1)); rec = all(j*a[j] <= m*sum(a[:j]) for j in range(1, k+1)); grow = prev is None or all(a[j] >= prev[j] for j in range(len(prev)))
        print(f"m={m} N={N}: two ways equal: {same if n <= two else 'way A only'}; n_(k-1)=m n_k and both sum rules: {rules(o, n, m)}; n_k={float(o[k]):.5f}; n_(k-j)<=B_j n_k: {below}; j a_j<=m sum: {rec}; a_j grows with N: {grow}")
        print("   a_j/B_j, j=1..8:", " ".join(f"{float(a[j]/B[j]):.4f}" for j in range(1, min(k, 8)+1)))
        if m > 1 and n in (7, 9): print(f"DATA {m} {N} "+" ".join(f"{float(x):.6g}" for x in a))
        prev = a
        if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss > 270e6: print("memory"); sys.exit(3)
# controls: a damaged coefficient, and the law with a wrong exponent
b6 = occ(way_b(6, 3), 6, 15); c = way_a(6, 3)
for name, l in (("largest orbital 14", sorted(c)[-2]), ("smallest partition", min(c))):
    d = dict(c); d[l] += 1; o = occ(d, 6, 15); eq = o == b6; bad += eq
    print(f"CONTROL one coefficient damaged ({name}): equal to way B: {eq}; n_(k-1)=m n_k: {o[-2] == 3*o[-1]}")
o = occ(way_a(7, 3), 7, 18); print("CONTROL exponent 2 instead of 3 at j=1:", o[-2] == comb(2, 1)*o[-1]); bad += o[-2] == 2*o[-1]
print("peak MB", round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)); print("RESULT ok" if not bad else "RESULT FAILED")
