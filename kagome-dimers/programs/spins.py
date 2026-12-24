#!/usr/bin/env python3
"""Program 1. The dimer model written with one two-valued variable per hexagon (Section 3 of the paper).
 A  theta_0, theta, w and the lengths l(B) from the geometry of the triangular lattice of hexagons, exact fractions, against the closed formulas
 B  Table 1: lower bounds for the gap and the size L from which the splitting is small, integer arithmetic with directed rounding; the ends of the window
 C  exact diagonalisation (floating point) in all four sectors of 3x4 and 4x4 hexagons
usage: spins.py          all parts (spins.py exact: A and B only), last line RESULT spins ok
       spins.py control  three altered statements; every one must be refused, the program then ends with status 1"""
import itertools, math, random, sys
from fractions import Fraction as Q
import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh
from cases import CASES, ONE, O, powers
RING = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]          # neighbours of a hexagon in cyclic order; corners i, i+1 with i even: up triangles
bad = []
def check(name, ok, text=""):
    print(("ok   " if ok else "FAIL ") + name, text, flush=True)
    if not ok: bad.append(name)

# ---- signs: the arrow of the site between hexagons p, q is eta(p,q) s_p s_q; eta gives product -1 around up and +1 around down triangles
def eta(p, q):
    d = (q[0] - p[0], q[1] - p[1])
    if d in ((-1, 0), (0, -1), (1, -1)): p, q, d = q, p, (-d[0], -d[1])
    if d == (1, 0): return -1 if p[1] % 2 else 1
    if d == (0, 1): return 1 if p[1] % 2 else -1
    assert d == (-1, 1); return 1
def dist(p, q):
    x, y = q[0] - p[0], q[1] - p[1]; return max(abs(x), abs(y), abs(x + y))
def pairing(S):                                                       # shortest set of sites with boundary S
    S = list(S)
    if not S: return 0
    return min(dist(S[0], S[i]) + pairing(S[1:i] + S[i + 1:]) for i in range(1, len(S)))
def characters(f):
    """f(k/2) of the star of hexagon 0 as a sum of products of hexagon variables: dict set of hexagons -> coefficient"""
    r = {}
    for Y in itertools.product((0, 1), repeat=5):
        Y = Y + (0,)                                                  # Y and its complement are the same function
        c = sum(f[sum(n) // 2] * (-1) ** sum(a * b for a, b in zip(n, Y)) for n in itertools.product((0, 1), repeat=6) if sum(n) % 2 == 0) / 32
        S, s = frozenset(), 1
        for i in range(6):
            if Y[i]:
                p, q = RING[i], RING[(i + 1) % 6]; S = S ^ {p, q}; s *= eta(p, q) * (-1 if i % 2 == 0 else 1)      # outward tip = +1
        r[S] = r.get(S, 0) + s * c
    return r
def orbits(r):
    """coefficients of the sum over all translates, one entry per translation class; moving by (0,1) multiplies by (-1)^(sum of coordinates)"""
    o = {}
    for S, c in r.items():
        if not S: continue
        a = min(S, key=lambda p: (p[1], p[0])); s = -1 if sum(x + y for x, y in S) * a[1] % 2 else 1
        T = frozenset((x - a[0], y - a[1]) for x, y in S); o[T] = o.get(T, 0) + s * c
    return o
def geometric(t, v):
    T = characters(t); W = orbits(characters([a - b for a, b in zip(v, t)]))
    th, w = {}, {}
    for S, c in T.items(): th[pairing(S)] = th.get(pairing(S), 0) + abs(c)
    for S, c in W.items():
        if c: w[pairing(S)] = w.get(pairing(S), 0) + abs(c)
    return T[frozenset()], th, w                                      # theta_0 and the parts of theta, w by length l(B)
def closed(t, v, wrong=False):
    a, b, c, d = t; e, f, g, h = [q - p for p, q in zip(t, v)]
    th0 = (a + 15 * b + 15 * c + d) / 32; g2, g3, tr = abs(e - f - g + h), abs(e - 3 * f + 3 * g - h), abs(a - 3 * b + 3 * c - d)
    th = {0: abs(th0), 1: 6 * abs(a + 5 * b - 5 * c - d) / 32, 2: (15 * abs(a - b - c + d) + 3 * tr) / 32, 3: 7 * tr / 32}
    return th0, th, {2: ((15 if wrong else 9) * g2 + 3 * g3) / 32, 3: 7 * g3 / 32}
same = lambda p, q: all(p.get(k, 0) == q.get(k, 0) for k in set(p) | set(q))

# ---- exponential function with directed rounding, numbers are integers over 10^40
D = 10 ** 40
def exp_up(q):
    q = Q(q); n = 0
    if q < 0: return -((-D * D) // exp_lo(-q))
    while q > Q(1, 2): q /= 2; n += 1
    s = term = Q(1)
    for j in range(1, 40): term = term * q / j; s += term; term = Q(math.ceil(term * D), D)
    s += 2 * term; z = math.ceil(s * D)
    for _ in range(n): z = -((-z * z) // D)
    return z
def exp_lo(q):
    q = Q(q); n = 0
    if q < 0: return D * D // exp_up(-q)
    while q > Q(1, 2): q /= 2; n += 1
    s = term = Q(1)
    for j in range(1, 40): term = Q(math.floor(term * q / j * D), D); s += term
    z = math.floor(s * D)
    for _ in range(n): z = z * z // D
    return z
def bound(t, v, m=Q(0)):
    """a rational y with 2 theta_0 y - theta (e^y - 1) >= w proved; returns (gap bound, splitting bound per hexagon) or None"""
    th0, th, w = closed(t, v)
    th = sum(c * Q(exp_up(m * k), D) for k, c in th.items()); w = sum(c * Q(exp_up(m * k), D) for k, c in w.items())
    if 2 * th0 <= th: return None
    f = lambda y: 2 * float(th0) * y - float(th) * math.expm1(y)
    lo, hi = 0.0, math.log(float(2 * th0 / th))
    if w == 0: y = Q(0)
    else:
        for _ in range(80):
            y = (lo + hi) / 2
            if f(y) >= float(w): hi = y
            else: lo = y
        y = Q(hi).limit_denominator(10 ** 13) + Q(1, 10 ** 11)        # proof below, the search is only a guess
    e = Q(exp_up(y), D)
    if 2 * th0 * y - th * (e - 1) < w or 2 * th0 - th * e <= 0: return None
    return 4 * (2 * th0 - th * e), 2 * (w + th * (e - 1))
def guess(t, v, m):
    """the same as bound in floating point, for the search only"""
    th0, th, w = closed(t, v); th0 = float(th0); th = sum(float(c) * math.exp(m * k) for k, c in th.items()); w = sum(float(c) * math.exp(m * k) for k, c in w.items())
    if 2 * th0 <= th: return None
    f = lambda y: 2 * th0 * y - th * math.expm1(y); lo, hi = 0.0, math.log(2 * th0 / th)
    if f(hi) <= w * (1 + 1e-9): return None
    for _ in range(60):
        y = (lo + hi) / 2
        if f(y) >= w: hi = y
        else: lo = y
    return 2 * (w + th * math.expm1(hi))
def size(t, v):
    """an even L_* and a proof (with one m, directed rounding) that on L x L tori with even L >= L_* the splitting bound is at most half of the gap bound"""
    g = bound(t, v)[0]; best = None
    if bound(t, v)[1] == 0: return 0
    for j in range(2400):
        m = 1e-5 * 1.005 ** j; b = guess(t, v, m)
        if b is None: break
        L = 10.0
        for _ in range(100): L = max(math.log(2 * b * L * L / float(g)) / m, 2 / m)
        if best is None or L < best[0]: best = (L, m)
    L = max(4, int(best[0]) + 1); L += L % 2; m = Q(best[1]).limit_denominator(10 ** 9); b = bound(t, v, m)[1]
    while L * L * b * Q(exp_up(-m * L), D) > g / 2 or m * L < 2: L += 2
    return L                                                          # for larger L the product L^2 e^{-mL} decreases since mL >= 2

# ---- exact diagonalisation: hexagon 0 has the fixed value +, flipping it is flipping all others
class Torus:
    def __init__(s, L1, L2, c1, c2):
        assert L2 % 2 == 0
        N = s.N = L1 * L2; n = N - 1; s.idx = np.arange(1 << n); s.masks = [(1 << n) - 1] + [1 << (h - 1) for h in range(1, N)]
        num = lambda p: p[0] % L1 + L1 * (p[1] % L2)
        spin = [np.zeros(1 << n, bool)] + [(s.idx >> (h - 1)) & 1 == 1 for h in range(1, N)]
        def down(p, q):                                               # True if the dimer of the site between p and q lies in the down triangle
            d = (q[0] - p[0], q[1] - p[1])
            if d in ((-1, 0), (0, -1), (1, -1)): p, q, d = q, p, (-d[0], -d[1])
            a = p if d != (-1, 1) else (p[0] - 1, p[1])               # cell of the bond
            x, y = a[0] % L1, a[1] % L2
            e = {(1, 0): y % 2 == 1, (0, 1): y % 2 == 0, (-1, 1): False}[d]
            if c1 and x == L1 - 1 and d != (0, 1): e = not e          # two cuts select the sector
            if c2 and y == L2 - 1 and d != (1, 0): e = not e
            return spin[num(p)] ^ spin[num(q)] ^ e
        s.half = []
        for y in range(L2):
            for x in range(L1):
                k = np.zeros(1 << n, np.int64)
                for i in range(6):
                    z = down((x + RING[i][0], y + RING[i][1]), (x + RING[(i + 1) % 6][0], y + RING[(i + 1) % 6][1])); k += (~z if i % 2 == 0 else z)
                assert not (k % 2).any(); s.half.append(k // 2)
    def levels(s, t, v, k=3):
        t, v = np.array([float(a) for a in t]), np.array([float(a) for a in v]); diag = sum(v[h] for h in s.half); amp = [t[h] for h in s.half]; to = [s.idx ^ m for m in s.masks]
        def mul(f):
            f = f.ravel(); r = diag * f
            for a, j in zip(amp, to): r = r - a * f[j]
            return r
        return np.sort(eigsh(LinearOperator((len(s.idx),) * 2, matvec=mul, dtype=float), k=k, which="SA", tol=1e-10, return_eigenvectors=False, v0=np.ones(len(s.idx)) + 1e-3 * np.cos(s.idx * 1.0)))
SECT = list(itertools.product((0, 1), repeat=2))

def exact():
    rng = random.Random(5); n = 0
    for _ in range(40):
        t = [Q(rng.randint(1, 60), 20) for _ in range(4)]; v = [Q(rng.randint(-40, 40), 20) for _ in range(4)]
        a, b = geometric(t, v), closed(t, v); n += a[0] == b[0] and same(a[1], b[1]) and same(a[2], b[2])
    check("A constants from the lattice = closed formulas", n == 40, "(%d of 40 random models, exact)" % n)
    lin = [[Q(3 + c * j) for j in range(4)] for c in (0, 1, -2)]
    check("A linear potentials are constants", all(not any(orbits(characters(f)).values()) for f in lin))
    for name, t, v in CASES:
        g, _ = bound(t, v); th0, th, w = closed(t, v); th, w = sum(th.values()), sum(w.values())
        print("ROW %-15s %.4f %.4f %.4f %.3f %d" % (name, th0, th, w, math.floor(g * 1000) / 1000, size(t, v)), flush=True)
    check("B window: condition holds at x = 0.7388", bound(powers(Q(7388, 10000)), O) is not None)
    check("B window: condition holds at x = 1.3535", bound(powers(Q(13535, 10000)), O) is not None)
    check("B window: |v_3| = 0.6506", all(bound(ONE, [s * Q(6506, 10000), Q(0), Q(0), Q(0)]) is not None for s in (1, -1)))
    print("     outside: x = 0.7387 %s, x = 1.3538 %s, v_3 = 0.6507 %s" % tuple("no bound" if b is None else "bound" for b in
          (bound(powers(Q(7387, 10000)), O), bound(powers(Q(13538, 10000)), O), bound(ONE, [Q(6507, 10000), Q(0), Q(0), Q(0)]))))
def spectrum():
    for L in ((3, 4), (4, 4)):
        tori = [Torus(*L, *s) for s in SECT]; ratio = []
        for name, t, v in CASES:
            E = [T.levels(t, v) for T in tori]; g = min(e[1] - e[0] for e in E); ratio.append(g / float(bound(t, v)[0]))
            print("GAP %dx%d %-15s %.4f splitting %.1e" % (L + (name, g, max(e[0] for e in E) - min(e[0] for e in E))), flush=True)
        check("C %dx%d gap in every sector at least the bound" % L, min(ratio) >= 1 - 1e-9, "smallest quotient %.3f" % min(ratio))
        for t, low in (([4, 3, 2, 1], 4), ([3, 2, 1, 0], 8 / 7), ([1, 2, 3, 4], 4)):
            E = [T.levels(t, O) for T in tori]; ok = all(abs(e[0] / T.N + (t[0] + t[3]) / 2) < 1e-8 and e[1] - e[0] >= low for e, T in zip(E, tori))
            check("C %dx%d t = %s: energy per hexagon -%.1f, gap >= %.3f" % (L + (t, (t[0] + t[3]) / 2, low)), ok, "gap %.4f" % min(e[1] - e[0] for e in E))

    tori = [Torus(4, 4, *s) for s in SECT]                            # outside the region, no claim of the paper
    for x in (Q(1, 2), Q(1, 10)):
        E = [T.levels(powers(x), O) for T in tori]; print("BEYOND 4x4 x=%.2f gap %.4f" % (float(x), min(e[1] - e[0] for e in E)), flush=True)

def control():
    t, v = [Q(7, 5), Q(1), Q(4, 5), Q(1)], [Q(1, 3), Q(0), Q(0), Q(0)]
    check("control 1: adjacent pairs of tips do not cancel", same(geometric(t, v)[2], closed(t, v, wrong=True)[2]))
    T = Torus(3, 4, 0, 0); e = T.levels([1] * 4, O)
    check("control 2: gap of the soluble model at least 4.04", e[1] - e[0] >= 4.04)
    t = v = [Q(1), Q(0), Q(0), Q(0)]; th0, th, w = closed(t, v); a, b = float(2 * th0), float(sum(th.values()))
    e = T.levels(t, v, 6); print("     t = v = (1,0,0,0): inequality (1.3) %s, 2 theta_0 > theta %s" % (a * math.log(a / b) - a + b > sum(w.values()), a > b))
    check("control 3: inequality (1.3) without 2 theta_0 > theta implies a simple ground state in each sector", e[1] - e[0] > 1e-9, "(levels %s)" % np.round(e[:4], 9))

if __name__ == "__main__":
    if sys.argv[1:] == ["control"]:
        control(); print("CONTROLS REFUSED %d of 3" % len(bad)); sys.exit(1 if len(bad) == 3 else 0)
    exact()
    if sys.argv[1:] != ["exact"]: spectrum()
    print("RESULT spins " + ("FAILED" if bad else "ok")); sys.exit(bool(bad))
