#!/usr/bin/env python3
"""Exact arithmetic (fractions, no floating point, standard library only).

  fold_exact.py              all checks; last line RESULT PASS or RESULT FAIL
  fold_exact.py control X    X = attraction, neighbour, signs, canonical: one hypothesis altered; must end with REFUSED

Part 1  signs of the two-copy fold and the four means behind Theorem 5, as identities between polynomials
Part 2  Theorem 5 for exact positive states: products of random hopping and repulsion steps applied to a vector (fixed N)
Part 3  Theorem 5 and the trace inequality for exact thermal states of hard cores
Part 4  Theorem 2 for random integer Hamiltonians; eigenvalues enclosed by exact root counting
Part 5  the counterexamples and the two examples without a converse
"""
import sys, random, resource
from fractions import Fraction as F
from itertools import product
from math import factorial

BAD = []
def check(name, ok, note=''):
    print(('ok    ' if ok else 'WRONG ') + name + (('  ' + note) if note else ''))
    if not ok: BAD.append(name)

# ---------------------------------------------------------------- Part 1: normal ordered products are commutative polynomials
class Poly:
    """polynomial in commuting symbols with coefficients re + i im (fractions); stands for a normal ordered operator"""
    def __init__(s, d=None): s.d = {k: v for k, v in (d or {}).items() if v != (0, 0)}
    def __add__(s, o):
        d = dict(s.d)
        for k, (a, b) in o.d.items():
            x, y = d.get(k, (F(0), F(0))); d[k] = (x + a, y + b)
        return Poly(d)
    def __mul__(s, o):
        d = {}
        for k, (a, b) in s.d.items():
            for l, (c, e) in o.d.items():
                m = tuple(sorted(k + l)); x, y = d.get(m, (F(0), F(0))); d[m] = (x + a*c - b*e, y + a*e + b*c)
        return Poly(d)
    def scale(s, re, im=0): return Poly({k: (a*re - b*im, a*im + b*re) for k, (a, b) in s.d.items()})
    def __sub__(s, o): return s + o.scale(F(-1))
    def __eq__(s, o): return not (s - o).d
def sym(*k): return Poly({(k,): (F(1), F(0))})
def P(x): return sym('P', x)
def M(x): return sym('M', x)
def Pd(x): return sym('Pd', x)
def Md(x): return sym('Md', x)
# sqrt2 * a_1, sqrt2 * a_2 and adjoints in terms of P and M
def a(i, x): return P(x) + M(x).scale(0, 1 if i == 1 else -1)
def ad(i, x): return Pd(x) + Md(x).scale(0, -1 if i == 1 else 1)
# sqrt2 * P, sqrt2 * M in terms of a_1, a_2
def A(i, x): return sym('a', i, x)
def Ad(i, x): return sym('ad', i, x)
def rP(x): return A(1, x) + A(2, x)
def rM(x): return (A(1, x) - A(2, x)).scale(0, -1)
def rPd(x): return Ad(1, x) + Ad(2, x)
def rMd(x): return (Ad(1, x) - Ad(2, x)).scale(0, 1)

def mean(p):
    """mean in a product of two equal states with a fixed particle number in each copy;
       result: polynomial in the symbols g(x,y) and G({x,x'},{y,y'})"""
    out = Poly()
    for k, c in p.d.items():
        cr = {1: [], 2: []}; an = {1: [], 2: []}
        for s in k: (cr if s[0] == 'ad' else an)[s[1]].append(s[2])
        if any(len(cr[i]) != len(an[i]) for i in (1, 2)): continue
        t = Poly({(): c})
        for i in (1, 2):
            if len(cr[i]) == 1: t = t * g(cr[i][0], an[i][0])
            elif len(cr[i]) == 2: t = t * sym('G', tuple(sorted(cr[i])), tuple(sorted(an[i])))
        out = out + t
    return out
def g(x, y): return sym('g', *sorted((x, y)))          # gamma is real and symmetric

def part1():
    h = F(1, 2); X, Y = 'x', 'y'
    check('hopping: a1x* a1y + a2x* a2y = Px* Py + Mx* My',
          (ad(1, X)*a(1, Y) + ad(2, X)*a(2, Y)).scale(h) == Pd(X)*P(Y) + Md(X)*M(Y))
    four = Poly()
    for i in (1, 2): four = four + ad(i, X)*ad(i, X)*a(i, X)*a(i, X)
    rhs = (Pd(X)*Pd(X)*P(X)*P(X) + Md(X)*Md(X)*M(X)*M(X) + (Pd(X)*Md(X)*M(X)*P(X)).scale(4)
           - Pd(X)*Pd(X)*M(X)*M(X) - Md(X)*Md(X)*P(X)*P(X)).scale(h)
    check('repulsion: conversion terms PP <-> MM have the coefficient -1/2', four.scale(F(1, 4)) == rhs)
    check('n1 - n2 = i(P*M - M*P)', (ad(1, X)*a(1, X) - ad(2, X)*a(2, X)).scale(h) == (Pd(X)*M(X) - Md(X)*P(X)).scale(0, 1))
    check('a1* a2* = (P*P* + M*M*)/2', (ad(1, X)*ad(2, X)).scale(h) == (Pd(X)*Pd(X) + Md(X)*Md(X)).scale(h))
    check('P*M* = (i/2)(a1*a1* - a2*a2*)', Pd(X)*Md(X) == (ad(1, X)*ad(1, X) - ad(2, X)*ad(2, X)).scale(0, h).scale(h))
    good = 0; pats = list(product(range(4), repeat=4))
    for x, u, y, v in pats:                              # all coincidences of the four sites x, x', y, y'
        G = sym('G', tuple(sorted((x, u))), tuple(sorted((y, v))))
        m1 = mean(rPd(x)*rPd(u)*rM(y)*rM(v)).scale(F(1, 4)); m2 = mean(rPd(x)*rMd(u)*rP(y)*rM(v)).scale(F(1, 4))
        good += (m1 == (g(x, y)*g(u, v) + g(x, v)*g(u, y) - G).scale(h)) and (m2 == (G + g(x, y)*g(u, v) - g(x, v)*g(u, y)).scale(h))
    check('means of P*P*MM and P*M*PM (all 256 patterns of sites)', good == len(pats))

# ---------------------------------------------------------------- Theorem 5 as a test (law_only: Theorem 1)
def worst(V, gam, four, law_only=False):
    """smallest slack of |det| <= G <= perm over all x,x',y,y' (or only of the pairs in law 1)"""
    w = None
    R = range(V)
    quad = [(x, y, y, x) for x in R for y in R if x != y] if law_only else [(x, u, y, v) for x in R for u in range(x, V) for y in R for v in range(y, V)]
    for x, u, y, v in quad:
        G = four(x, u, y, v); p, q = gam[x][y]*gam[u][v], gam[x][v]*gam[u][y]
        s = min(p + q - G, G - abs(p - q)); w = s if w is None else min(w, s)
    return w

# ---------------------------------------------------------------- Part 2: states as polynomials in z_1..z_V, exact
def ff(n, k):
    r = 1
    for j in range(k): r *= n - j
    return r
def hop_step(f, x, y, s):                                # z_y -> z_y + s z_x : exp(s a_x* a_y)
    out = {}
    for n, c in f.items():
        for k in range(n[y] + 1):
            m = list(n); m[y] -= k; m[x] += k; m = tuple(m)
            out[m] = out.get(m, 0) + c*F(ff(n[y], k), factorial(k))*s**k
    return out
def state_means(f, V):
    w = {n: c for n, c in f.items() if c}
    def fac(n):
        r = 1
        for j in n: r *= factorial(j)
        return r
    nrm = sum(c*c*fac(n) for n, c in w.items())
    def low(sites):
        out = {}
        for n, c in w.items():
            m = list(n); k = 1
            for x in sites: k *= m[x]; m[x] -= 1
            if k: out[tuple(m)] = out.get(tuple(m), 0) + c*k
        return out
    def ip(p, q): return sum(c*q[n]*fac(n) for n, c in p.items() if n in q)/nrm
    L1 = [low((x,)) for x in range(V)]; L2 = {(x, y): low((x, y)) for x in range(V) for y in range(x, V)}
    gam = [[ip(L1[x], L1[y]) for y in range(V)] for x in range(V)]
    return gam, lambda x, u, y, v: ip(L2[tuple(sorted((x, u)))], L2[tuple(sorted((y, v)))])
def random_state(rng, mode=None):
    V = rng.choice((2, 3, 3, 4)); N = rng.choice((2, 2, 3, 3, 4)) if V < 4 else rng.choice((2, 2, 3))
    f = {tuple(N if x == 0 else 0 for x in range(V)): F(1)}
    hard = rng.random() < .3
    if hard: N = min(N, V - 1) or 1; f = {tuple(1 if x < N else 0 for x in range(V)): F(1)}
    sg = {}
    for x in range(V):
        for y in range(x): sg[x, y] = sg[y, x] = -1 if mode == 'signs' and rng.random() < .5 else 1
    for _ in range(rng.randint(3, 6)):
        for _ in range(rng.randint(1, 2*V)):
            x, y = rng.sample(range(V), 2); s = F(rng.randint(1, 6), rng.randint(2, 8))*sg[x, y]
            f = hop_step(f, x, y, s)
            if hard: f = {n: c for n, c in f.items() if max(n) < 2}
            if hard and not any(f.values()): return random_state(rng, mode)
        for x in range(V):
            q = F(rng.randint(1, 8), 8) if not hard else F(0)
            if mode == 'attraction': q = F(rng.randint(8, 24), 8)
            if hard and mode != 'attraction': continue
            f = {n: c*q**(n[x]*(n[x] - 1)//2) for n, c in f.items()}
        if mode == 'neighbour':
            for x in range(V):
                q = F(rng.randint(0, 8), 8); y = (x + 1) % V
                f = {n: c*q**(n[x]*n[y]) for n, c in f.items()}
        if not any(f.values()): return random_state(rng, mode)
    return V, f
def part2(count, mode=None, seed=11):
    rng = random.Random(seed); viol = 0; w = None
    for _ in range(count):
        V, f = random_state(rng, mode); gam, four = state_means(f, V)
        s = worst(V, gam, four); w = s if w is None else min(w, s); viol += s < 0
    return viol, w

# ---------------------------------------------------------------- Part 3: hard cores, thermal states as matrices
def mat_mul(A, B):
    Bt = list(zip(*B)); return [[sum(p*q for p, q in zip(r, c) if p and q) for c in Bt] for r in A]
def thermal(rng, V):
    """T^t T for a product T of steps exp(tau(hop_xy + hop_yx)) and y^n; symmetric, entries >= 0"""
    D = 1 << V; T = [[F(int(i == j)) for j in range(D)] for i in range(D)]
    for _ in range(rng.randint(2, 6)):
        x, y = rng.sample(range(V), 2); r = F(rng.randint(1, 5), rng.randint(6, 9)); c, s = (1 + r*r)/(1 - r*r), 2*r/(1 - r*r)
        for j in range(D):
            for i in range(D):
                if (i >> x) & 1 and not (i >> y) & 1:
                    k = i ^ (1 << x) ^ (1 << y); u, v = T[i][j], T[k][j]; T[i][j], T[k][j] = c*u + s*v, s*u + c*v
        z = F(rng.randint(2, 9), 6); x = rng.randrange(V)
        T = [[e*z if (i >> x) & 1 else e for e in row] for i, row in enumerate(T)]
    return mat_mul(list(map(list, zip(*T))), T)
def thermal_means(W, V, N=None):
    D = 1 << V; idx = [i for i in range(D) if N is None or bin(i).count('1') == N]; Z = sum(W[i][i] for i in idx); S = set(idx)
    def low(i, sites):
        for x in sites:
            if not (i >> x) & 1: return None
            i ^= 1 << x
        return i
    def m(cr, an):                                        # Tr W prod a_c* prod a_a
        t = F(0); pre = {}
        for j in idx:
            l = low(j, cr)
            if l is not None: pre.setdefault(l, []).append(j)
        for i in idx:
            l = low(i, an)
            for j in pre.get(l, ()) if l is not None else (): t += W[i][j]
        return t/Z
    gam = [[m((x,), (y,)) for y in range(V)] for x in range(V)]
    return gam, lambda x, u, y, v: m((x, u), (y, v))
def part3(count, seed=5):
    rng = random.Random(seed); w = None; tr = None; can = 0
    for _ in range(count):
        V = rng.choice((2, 3, 3, 4)); W = thermal(rng, V); s = worst(V, *thermal_means(W, V)); w = s if w is None else min(w, s)
        W2 = mat_mul(W, W); bits = [bin(i).count('1') for i in range(1 << V)]
        Z = [sum(W[i][i] for i in range(1 << V) if bits[i] == n) for n in range(V + 1)]
        Z2 = [sum(W2[i][i] for i in range(1 << V) if bits[i] == n) for n in range(V + 1)]
        for n in range(V + 1):
            al = sum((-1)**abs(k)*Z[n + k]*Z[n - k] for k in range(-n, n + 1) if n + abs(k) <= V)
            s = (Z2[n] - abs(al))/Z2[n]; tr = s if tr is None else min(tr, s)
        N = rng.randint(1, V - 1); can += worst(V, *thermal_means(W, V, N), law_only=True) < 0
    return w, tr, can

# ---------------------------------------------------------------- exact spectra: characteristic polynomial and Descartes' rule
def charpoly(A):
    """coefficients c_0..c_n of det(z - A), lowest first (Faddeev-LeVerrier)"""
    n = len(A); M_ = [[F(0)]*n for _ in range(n)]; c = [F(0)]*n + [F(1)]
    for k in range(1, n + 1):
        M_ = mat_mul(A, M_)
        for i in range(n): M_[i][i] += c[n - k + 1]
        AM = mat_mul(A, M_); c[n - k] = -sum(AM[i][i] for i in range(n))/k
    return c
def shift(c, s):
    c = list(c); n = len(c)
    for i in range(n - 1):
        for j in range(n - 2, i - 1, -1): c[j] += s*c[j + 1]
    return c
def below(c, s):
    """(number of roots < s, number = s) of a polynomial with only real roots: Descartes' rule is exact"""
    d = shift(c, F(s)); z = 0
    while d[z] == 0: z += 1
    sg = [x > 0 for x in d if x != 0]; pos = sum(p != q for p, q in zip(sg, sg[1:])); return len(c) - 1 - pos - z, z
def root(c, k, eps=F(1, 2**24)):
    """interval of length <= eps that contains the k-th eigenvalue (k = 0, 1, ...)"""
    B = F(1)
    while not (below(c, -B)[0] == 0 and below(c, B)[0] > k): B *= 2
    lo, hi = -B, B
    while hi - lo > eps:
        m = (lo + hi)/2
        if below(c, m)[0] > k: hi = m
        else: lo = m
    return lo, hi
def boson_matrix(V, N, t, v, U, W=None):
    """similar to H (not symmetric): acts on the coefficients of polynomials, so that all entries are rational"""
    basis = [n for n in product(range(N + 1), repeat=V) if sum(n) == N and all(U[x] is not None or n[x] < 2 for x in range(V))]
    pos = {n: i for i, n in enumerate(basis)}; A = [[F(0)]*len(basis) for _ in basis]
    for n, j in pos.items():
        A[j][j] += sum(v[x]*n[x] + (F(U[x])*n[x]*(n[x] - 1)/2 if U[x] is not None else 0) for x in range(V))
        if W: A[j][j] += sum(W[x][y]*n[x]*n[y] for x in range(V) for y in range(x))
        for x in range(V):
            for y in range(V):
                if x != y and t[x][y] and n[y]:
                    m = list(n); m[y] -= 1; m[x] += 1; i = pos.get(tuple(m))
                    if i is not None: A[i][j] -= F(t[x][y])*n[y]
    return basis, A
def kernel(A, E):
    n = len(A); B = [[A[i][j] - (E if i == j else 0) for j in range(n)] for i in range(n)]; piv = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, n) if B[i][c] != 0), None)
        if p is None: continue
        B[r], B[p] = B[p], B[r]; q = B[r][c]; B[r] = [x/q for x in B[r]]
        for i in range(n):
            if i != r and B[i][c] != 0:
                q = B[i][c]; B[i] = [x - q*y for x, y in zip(B[i], B[r])]
        piv.append(c); r += 1
    free = [c for c in range(n) if c not in piv]; out = []
    for f in free:
        w = [F(0)]*n; w[f] = F(1)
        for i, c in enumerate(piv): w[c] = -B[i][f]
        out.append(w)
    return out
def exact_level(c, E, name):
    lo, mult = below(c, E); check(name, lo == 0 and mult >= 1, 'multiplicity %d' % mult); return mult

def part4(count, seed=3):
    rng = random.Random(seed); w = None; n = 0
    while n < count:
        V = rng.choice((2, 3, 3)); N = rng.choice((1, 2, 2, 3)) if V == 2 else rng.choice((1, 1, 2))
        t = [[0]*V for _ in range(V)]
        for x in range(1, V):
            for y in range(x):
                if y == x - 1 or rng.random() < .5: t[x][y] = t[y][x] = rng.randint(1, 4)
        v = [rng.randint(-3, 3) for _ in range(V)]; U = [rng.choice((0, 1, 2, 5, 12, None)) for _ in range(V)]
        if N + 1 > (V if all(u is None for u in U) else 99): continue
        c = [charpoly(boson_matrix(V, m, t, v, U)[1]) for m in (N - 1, N, N + 1)]
        e = [root(p, 0) for p in c]; e1 = root(c[1], 1)
        s = e1[1] + e[1][1] - e[2][0] - e[0][0]; w = s if w is None else min(w, s); n += 1   # upper end of the enclosure
        if s < 0: check('Theorem 2, system %d' % n, False)
    return w

# ---------------------------------------------------------------- Part 5
def ring4(t, d, W):
    T = [[0]*4 for _ in range(4)]; w = [[0]*4 for _ in range(4)]
    for x in range(4): y = (x + 1) % 4; T[x][y] = T[y][x] = t; w[x][y] = w[y][x] = W
    for x in range(2): T[x][x + 2] = T[x + 2][x] = d
    return T, w
def tab(name, *vals): print('TAB', name, ' '.join('%.6f' % float(x) for x in vals))
def example(name, V, N, t, U, W, E, second):
    """E = (E(N-1), E(N), E(N+1)) or None entries; second = second eigenvalue with N particles"""
    zero = [0]*V; levels = []
    for m, e in zip((N - 1, N, N + 1), E):
        if e is None: levels.append(None); continue
        b, A = boson_matrix(V, m, t, zero, U, W); c = charpoly(A)
        mu = exact_level(c, F(e), '%s: lowest energy %s for %d particle(s)' % (name, e, m)); levels.append((b, A, mu, c))
    b, A, mu, c = levels[1]; n0, z = below(c, F(second)); check('%s: second eigenvalue %s' % (name, second), n0 == 1 and z >= 1)
    if mu > 1: return None
    f = dict(zip(b, kernel(A, F(E[1]))[0])); return state_means(f, V)
def cov(gam, four, x, y): return four(x, y, x, y) - gam[x][x]*gam[y][y]
def part5():
    HC = [None]*4
    T, w = ring4(1, 0, 2); gam, four = example('ring, neighbour repulsion 2', 4, 2, T, HC, w, (-2, -2, 2), 0)
    c1, c2 = cov(gam, four, 0, 1), cov(gam, four, 0, 2)
    check('ring, neighbour repulsion 2: neutral gap 2 < charge gap 4; -1/6 and 1/9, 1/12 and 1/36',
          (c1, gam[0][1]**2, c2, gam[0][2]**2) == (F(-1, 6), F(1, 9), F(1, 12), F(1, 36))); tab('neighbour', 2, 4, c1, gam[0][1]**2, c2, gam[0][2]**2)
    T, w = ring4(15, -7, 0); gam, four = example('ring, diagonals -7', 4, 2, T, HC, None, (-23, -36, -23), -14)
    c1, c2 = cov(gam, four, 0, 1), cov(gam, four, 0, 2)
    check('ring, diagonals -7: neutral gap 22 < charge gap 26; -25/172 and (15/43)^2', (c1, gam[0][1]) == (F(-25, 172), F(15, 43)) and -c1 > gam[0][1]**2)
    tab('signs', 22, 26, c1, gam[0][1]**2, c2, gam[0][2]**2)
    T2 = [[0, 1], [1, 0]]; gam, four = example('two sites, attraction -3', 2, 2, T2, [-3, -3], None, (-1, -4, None), -3)
    c1 = cov(gam, four, 0, 1); check('two sites, attraction -3: -4/5 and 16/25', (c1, gam[0][1]) == (F(-4, 5), F(4, 5))); tab('attraction', c1, gam[0][1]**2)
    gam, four = example('two sites, neighbour repulsion 4 and U = 1', 2, 2, T2, [1, 1], [[0, 4], [4, 0]], (-1, 0, None), 1)
    check('two sites, neighbour repulsion 4 and U = 1: same state', cov(gam, four, 0, 1) == F(-4, 5) and gam[0][1] == F(4, 5))
    W = [[F(1), 0, 0, 0], [0, F(5, 4), F(3, 4), 0], [0, F(3, 4), F(5, 4), 0], [0, 0, 0, F(1)]]     # exp(beta H) with cosh = 5/4, sinh = 3/4
    gam, four = thermal_means(W, 2, 1); c1 = cov(gam, four, 0, 1); check('canonical, one particle on two sites, tanh = 3/5', c1 == F(-1, 4) and gam[0][1] == F(3, 10)); tab('canonical', c1, gam[0][1]**2)
    c = charpoly(boson_matrix(2, 3, T2, [0, 0], [-3, -3])[1]); lo, hi = root(c, 0)
    check('two sites, attraction -3: E(3) = -7 - sqrt 7, so the charge gap is -sqrt 7', lo < hi < -7 and (hi + 7)**2 <= 7 <= (lo + 7)**2)
    T3 = [[-int(x != y) for y in range(3)] for x in range(3)]; c = [charpoly(boson_matrix(3, N, T3, [0]*3, [None]*3)[1]) for N in (1, 2)]
    check('triangle, hopping -1, hard cores: E(1) = -1 twice, E(2) = -1; neutral gap 0 < charge gap 1', below(c[0], -1) == (0, 2) and below(c[1], -1)[0] == 0 and below(c[1], -1)[1] > 0)
    for V in (3, 4, 5):                                     # complete graph, hard cores, hopping 1 (t/V in the paper)
        T = [[int(x != y) for y in range(V)] for x in range(V)]; ok = True
        for N in range(1, V):
            c = charpoly(boson_matrix(V, N, T, [0]*V, [None]*V)[1]); ok &= below(c, F(-N*(V - N))) == (0, 1) and below(c, F(-N*(V - N) + V))[0] == 1 and below(c, F(-N*(V - N) + V))[1] >= 1
        check('complete graph, %d sites: E(N) = -N(V-N), neutral gap V, charge gap 2' % V, ok)

def main():
    if sys.argv[1:2] == ['control']:
        k = sys.argv[2]
        if k == 'canonical': n, v = 40, part3(40)[2]
        else: n = 60; v, w = part2(60, k)
        print(('REFUSED' if v else 'NOT REFUSED') + ' %s: Theorem %d violated in %d of %d exact states' % (k, 1 if k == 'canonical' else 5, v, n)); return 1 if v else 0
    part1()
    v, w = part2(200); check('Theorem 5, 200 exact states with fixed N, all sites x,x\',y,y\'', v == 0 and w >= 0, 'smallest slack %.3g' % float(w))
    w, tr, can = part3(60); check('Theorem 5, 60 exact thermal states of hard cores', w >= 0, 'smallest slack %.3g' % float(w))
    check('trace inequality, the same 60 systems, all N', tr >= 0, 'smallest relative slack %.3g' % float(tr))
    w = part4(40); check('Theorem 2, 40 integer Hamiltonians, enclosures of length 2^-24', w >= 0, 'smallest upper end %.3g' % float(w))
    part5()
    print('RESULT', 'FAIL' if BAD else 'PASS', '%d wrong' % len(BAD)); print('peak memory below 600 MB:', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss < 6e8*(1 if sys.platform == 'darwin' else 1/1024))
    return 1 if BAD else 0
if __name__ == '__main__': sys.exit(main())
