"""Program B for Proposition 2.1 and Table 1 (no code shared with plaquette_ball.py).   python plaquette_integer.py U_num U_den [wrong-edge|double-alpha]
Two plaquettes = 8 sites, orbital 2*site+spin, Slater determinants stored as integers.  Exact rational arithmetic (fractions);
doubles propose vectors (rounded to multiples of 2^-52), all residuals and inertias are exact.  Square roots are enclosed by isqrt."""
import sys, itertools, math, numpy as np
from fractions import Fraction as Q
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import cg
U = Q(int(sys.argv[1]), int(sys.argv[2])); ctl = sys.argv[3] if len(sys.argv) > 3 else ""
def refuse(t): print("REFUSED:", t); sys.exit(1)
def bonds(o): return [(o, o + 1), (o + 1, o + 2), (o + 2, o + 3), (o + 3, o)]
CON = [(1, 4), (2, 7)] if ctl != "wrong-edge" else [(1, 4), (2, 5)]
def hop(s, p, q):                       # c+_p c_q |s>
    if not s >> q & 1 or s >> p & 1: return None
    t = s ^ (1 << q); return t | 1 << p, 1 - 2 * ((bin(s & ((1 << q) - 1)).count("1") + bin(t & ((1 << p) - 1)).count("1")) & 1)
def hopping(v, bl):                     # -sum (c+c + h.c.) applied to a dict
    o = {}
    for s, x in v.items():
        for a, b in bl:
            for sp in (0, 1):
                for p, q in ((2 * a + sp, 2 * b + sp), (2 * b + sp, 2 * a + sp)):
                    r = hop(s, p, q)
                    if r: o[r[0]] = o.get(r[0], 0) - r[1] * x
    return o
dbl = lambda s: bin(s & (s >> 1) & 0x5555).count("1")
def ham(v, bl):
    o = hopping(v, bl)
    for s, x in v.items():
        if dbl(s): o[s] = o.get(s, 0) + U * dbl(s) * x
    return o
dot = lambda a, b: sum(x * b[k] for k, x in a.items() if k in b)
def up(x): x = Q(x); n = 1 << 120; return Q(math.isqrt(int(x * n * n)) + 1, n)            # upper bound of a square root
def dets(nu, nd): return [sum(1 << 2 * i for i in a) + sum(1 << 2 * i + 1 for i in b) for a in itertools.combinations(range(4), nu) for b in itertools.combinations(range(4), nd)]
sect = {(a, b): dets(a, b) for a in range(5) for b in range(5)}; mats = {}
for k, b in sect.items():
    p = {s: i for i, s in enumerate(b)}; M = [[Q(0)] * len(b) for _ in b]
    for s in b:
        for t, x in ham({s: Q(1)}, bonds(0)).items(): M[p[t]][p[s]] = x
    mats[k] = M
def below(k, t):                        # number of eigenvalues below t; exact elimination on integers scaled by a common denominator
    M = mats[k]; n = len(M); D = math.lcm(t.denominator, U.denominator); a = [[int(M[i][j] * D) - (int(t * D) if i == j else 0) for j in range(n)] for i in range(n)]
    c, prev, sgn = 0, 1, 1                # Bareiss: the leading minors appear as pivots
    for p in range(n):
        d = a[p][p]
        if d == 0: raise ZeroDivisionError
        c += (d > 0) != (prev > 0)
        for i in range(p + 1, n):
            for j in range(p + 1, n): a[i][j] = (a[i][j] * d - a[i][p] * a[p][j]) // prev
        prev = d
    return c
fl = {k: np.array([[float(x) for x in r] for r in M]) for k, M in mats.items()}
rnd = lambda x: Q(round(float(x) * 2 ** 52), 2 ** 52)
def ground(k):
    ev, v = np.linalg.eigh(fl[k]); s = rnd((ev[0] + ev[1]) / 2)
    if below(k, s) != 1: refuse("ground state not simple")
    j = int(np.argmax(abs(v[:, 0]))); sg = 1 if v[j, 0] > 0 else -1
    x = {b: sg * rnd(t) for b, t in zip(sect[k], v[:, 0])}; n2 = dot(x, x); hx = ham(x, bonds(0)); e = dot(x, hx) / n2
    r2 = (dot(hx, hx) - e * e * n2) / n2; assert r2 >= 0
    return x, (e - r2 / (s - e), e), up(2 * r2) / (s - e) + abs(n2 - 1)      # Temple; distance of x from the normalised vector
x4, E4, d4 = ground((2, 2)); x2, E2, d2 = ground((1, 1))
mu = ((E4[0] - E2[1]) / 2, (E4[1] - E2[0]) / 2); e0 = (2 * E2[0] - E4[1], 2 * E2[1] - E4[0]); wid = (mu[1] - mu[0]) * 16 + 2 * (e0[1] - e0[0])
muf, e0f = float(mu[0]), float(e0[0]); lev = sorted((e - muf * sum(k) - e0f, k) for k in sect for e in np.linalg.eigvalsh(fl[k]))
if lev[0][0] < -1e-7 or sum(l < 1e-7 for l, _ in lev) != 2: refuse("(P1) fails: lowest levels of k %s" % (lev[:3],))
g = rnd(lev[2][0] * 0.998)
for k in sect:
    if k[0] >= k[1] and below(k, e0[1] + mu[1] * sum(k) + g) != (k in ((1, 1), (2, 2))): refuse("(P1) in sector %s" % (k,))
print("CERT U=%s (P1): gap g >= %.8f, exact inertia in all sectors; E(4) in [%.12f, +%.0e], E(2) in [%.12f, +%.0e]" % (U, g, E4[0], E4[1] - E4[0], E2[0], E2[1] - E2[0]))
shift = lambda v: {s << 8: x for s, x in v.items()}
def product(a, b): return {s | t: x * y for s, x in a.items() for t, y in shift(b).items()}
ring2 = bonds(0) + bonds(4); mu0, e00 = mu[0], e0[0]
def Kap(v):
    o = ham(v, ring2)
    for s, x in v.items(): o[s] = o.get(s, 0) - (mu0 * bin(s).count("1") + 2 * e00) * x
    return o
def solve(F):                           # approximate K^{-1}F by conjugate gradients, exact residual norm
    b = sorted(set(F)); seen = set(b); stack = list(b)
    while stack:
        for t in hopping({stack.pop(): 1}, ring2):
            if t not in seen: seen.add(t); stack.append(t)
    b = sorted(seen); p = {s: i for i, s in enumerate(b)}; r, c, d = [], [], []
    for s in b:
        for t, x in Kap({s: 1}).items(): r.append(p[t]); c.append(p[s]); d.append(float(x))
    M = csr_matrix((d, (r, c)), shape=(len(b),) * 2); f = np.array([float(F.get(s, 0)) for s in b]); y = np.zeros(len(b))
    for _ in range(3): y = y + cg(M, f - M @ y, rtol=1e-13, maxiter=20000)[0]
    Y = {s: rnd(t) for s, t in zip(b, y) if abs(t) > 1e-15}; KY = Kap(Y); R = {s: F.get(s, 0) - KY.get(s, 0) for s in set(F) | set(KY)}
    return Y, KY, up(dot(R, R)) + wid * up(dot(Y, Y))
x = {4: x4, 2: x2}; dv = d4 + d2 + d4 * d2; TT = {k: hopping(product(x[k[0]], x[k[1]]), CON) for k in ((4, 4), (2, 2), (2, 4), (4, 2))}
SO = {k: solve(F) for k, F in TT.items()}
def el(l, r):                           # - <l| T K^{-1} T |r>, second order in the residuals, |T| <= 4
    (Yl, KYl, rl), (Yr, KYr, rr) = SO[l], SO[r]; v = -(dot(Yl, TT[r]) + dot(TT[l], Yr) - dot(Yl, KYr)); e = rl * rr / (2 * g) + wid * up(dot(Yl, Yl)) * up(dot(Yr, Yr)) + 16 * (4 * dv + 4 * dv * dv) / (2 * g)
    return Iv(v - e, v + e)
class Iv:                               # rational intervals, rounded outward to multiples of 2^-100
    def __init__(s, a, b=None): b = a if b is None else b; n = 1 << 100; s.a = Q(math.floor(Q(a) * n), n); s.b = Q(math.ceil(Q(b) * n), n)
    def __add__(s, o): o = iv(o); return Iv(s.a + o.a, s.b + o.b)
    def __neg__(s): return Iv(-s.b, -s.a)
    def __sub__(s, o): return s + (-iv(o))
    def __mul__(s, o): o = iv(o); t = [s.a * o.a, s.a * o.b, s.b * o.a, s.b * o.b]; return Iv(min(t), max(t))
    def __truediv__(s, o): o = iv(o); assert o.a > 0 or o.b < 0; return s * Iv(1 / o.b, 1 / o.a)
    def root(s): return Iv(max(Q(0), up(s.a) - Q(2, 1 << 120)), up(s.b))
    def __abs__(s): return s if s.a > 0 else -s if s.b < 0 else Iv(0, max(-s.a, s.b))
    __radd__ = __add__; __rmul__ = __mul__
    def __str__(s): return "%.10f+-%.0e" % ((s.a + s.b) / 2, (s.b - s.a) / 2)
iv = lambda t: t if isinstance(t, Iv) else Iv(t)
e44, e22, e24, e42, X = el((4, 4), (4, 4)), el((2, 2), (2, 2)), el((2, 4), (2, 4)), el((4, 2), (4, 2)), el((2, 4), (4, 2))
print("CERT e44=%s e22=%s e24=%s e42=%s X=%s" % (e44, e22, e24, e42, X))
if not X.b < 0: refuse("(P2): X is not negative")
if not max(e24.b, e42.b) < min(e44.a, e22.a): refuse("(P3)")
def pairop(v):                          # sum over edges of sign * (c_{j dn} c_{i up} + c_{i dn} c_{j up})
    o = {}
    for (i, j), sg in zip(bonds(0), (1, -1, 1, -1)):
        for p, q in ((2 * i, 2 * j + 1), (2 * j, 2 * i + 1)):
            for s, y in v.items():
                if s >> p & 1 and s >> q & 1:
                    t = s ^ (1 << p); k = bin(s & ((1 << p) - 1)).count("1") + bin(t & ((1 << q) - 1)).count("1"); o[t ^ (1 << q)] = o.get(t ^ (1 << q), 0) + sg * (-1) ** k * y
    return o
w0 = dot(x2, pairop(x4)); w = abs(Iv(w0 - 9 * dv, w0 + 9 * dv))
if not w.a > 0: refuse("(P4)")
u = e24 - e44; V0 = e44 + e22 - 2 * e24; aX = -X; v = u + V0; r1 = (u * u + 8 * aX * aX).root(); r2 = (v * v + 8 * aX * aX).root(); h = Q(1, 2)
n1 = iv(h) - u / r1 * h; n2 = iv(h) + v / r2 * h                       # weight of the middle for m=1, weight of (1,3) for m=2
dm = iv(1) - n2 - n1; de = (iv(1) - dm) * h; al2 = de / (dm * -2)
re = (n1 * (iv(1) - n2) * h).root() + ((iv(1) - n1) * n2 * h).root(); rm = ((iv(1) - n1) * (iv(1) - n2)).root(); c = w * (2 * re + rm)
def Delta(a2): return V0 * de * (de + 2 * iv(a2) * dm) / (2 * aX * re * (re + 2 * iv(a2) * rm))
print("CERT |w|=%s alpha_*=%s J'=%s c=%s r_end=%s r_mid=%s delta_mid=%s" % (w, al2.root(), aX * re * (re + 2 * al2 * rm), c, re, rm, dm))
if ctl == "double-alpha" and not Delta(4 * al2).a >= 0: refuse("ratio 2 alpha_*: V' is negative, Delta=%s" % Delta(4 * al2))
z = Q(1, 10); a10 = ((V0 * de * de - 2 * z * aX * re * re) / (4 * z * aX * re * rm - 2 * V0 * de * dm)).root()
print("CERT Delta(0)=%s Delta(99/100)=%s Delta(1)=%s ratio with Delta=1/10: %s" % (Delta(0), Delta(Q(9801, 10000)), Delta(1), a10))
print("CERT 99/100 in window: %s ; 1 in window: %s" % (al2.a > Q(9801, 10000) and a10.b < Q(99, 100), al2.a > 1))
print("RESULT B OK")
