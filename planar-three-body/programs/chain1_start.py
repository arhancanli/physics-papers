"""Chain 1, check C12: certified distance between the printed state vectors, put into the plane orthogonal to the total angular momentum, and the point K(theta) of the torus.
Python integers only: numbers are intervals [lo,hi] in units of 2^-300, every operation is rounded outwards; the Fourier sum is taken in units of 2^-200 with a counted error.

usage: python chain1_start.py family.bin start.txt angles.txt     (start.txt: GM, X1, V1, X2, V2 as printed; angles.txt: four decimal numbers)
Definition: u_j = V_j - (mu_1 V_1 + mu_2 V_2)/(1 + mu_1 + mu_2), C = sum mu_j X_j x u_j, e3 = C/|C|, e1 = unit vector along (0,1,0) x e3, e2 = e3 x e1,
x*_j = (X_j.e1 + i X_j.e2)/l, u*_j = (u_j.e1 + i u_j.e2)/V, l = nu^(-2/3) au, V = (GM_sun/l)^(1/2), nu = 0.03395880413."""
import sys, math, numpy as np
from fractions import Fraction as Q
P = 300
ONE = 1 << P
class Iv:
    def __init__(s, a, b=None): s.a, s.b = a, a if b is None else b
    @staticmethod
    def of(q):
        q = Q(q)
        return Iv((q.numerator << P) // q.denominator, -((-q.numerator << P) // q.denominator))
    def __neg__(s): return Iv(-s.b, -s.a)
    def __add__(s, o): return Iv(s.a + o.a, s.b + o.b)
    def __sub__(s, o): return Iv(s.a - o.b, s.b - o.a)
    def __mul__(s, o):
        v = [x * y for x in (s.a, s.b) for y in (o.a, o.b)]
        return Iv(min(v) >> P, -(-max(v) >> P))
    def inv(s):
        assert s.a > 0
        return Iv((ONE * ONE) // s.b, -((-ONE * ONE) // s.a))
    def sqrt(s):
        assert s.a >= 0
        return Iv(math.isqrt(s.a << P), math.isqrt(s.b << P) + 1)
    def top(s): return max(abs(s.a), abs(s.b))
def cube_root(q):  # of a positive rational number
    n = (q.numerator << 3 * P) // q.denominator
    lo, hi = 0, 1 << (n.bit_length() // 3 + 2)
    while hi - lo > 1:
        c = (lo + hi) // 2
        if c**3 <= n: lo = c
        else: hi = c
    return Iv(lo, lo + 1)
D = {}
for line in open(sys.argv[2]):
    t = line.split()
    if t and t[0] != '#': D[t[0]] = [Q(x) for x in t[1:]]
ang = [Q(x) for x in open(sys.argv[3]).read().split()]
assert len(ang) == 4
f = open(sys.argv[1], 'rb')
rd = lambda n: [int.from_bytes(f.read(16), 'little', signed=True) for _ in range(n)]
box, cnt = None, 0
for d in range(4):
    h = rd(4)
    box = box or h[:3]
    rd(4 * h[3])
    cnt += h[3]
rd(4 * cnt)
mu = [Q(x, 2**120) for x in rd(2)]
rd(2)
ratio = [D['GM'][j + 1] / D['GM'][0] for j in (0, 1)]
print('mass ratios of the model minus GM_j/GM_sun, relative: %.2e %.2e' % tuple(float(m / r - 1) for m, r in zip(mu, ratio)), ' 1/mu: %.9f %.9f' % tuple(float(1 / m) for m in mu))
# ---- printed numbers -> plane; rational arithmetic up to the square roots
X = [D['X1'], D['X2']]
V = [D['V1'], D['V2']]
cross = lambda a, b: [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
dot = lambda a, b: sum(x * y for x, y in zip(a, b))
vb = [(mu[0] * V[0][i] + mu[1] * V[1][i]) / (1 + mu[0] + mu[1]) for i in range(3)]
U = [[V[j][i] - vb[i] for i in range(3)] for j in (0, 1)]
C = [sum(mu[j] * cross(X[j], U[j])[i] for j in (0, 1)) for i in range(3)]
E1 = cross([0, 1, 0], C)             # not normalised: e1 = E1/|E1|
E2 = cross(C, E1)                    # e2 = e3 x e1 = C x E1 / (|C| |E1|)
n1, n2 = Iv.of(dot(E1, E1)).sqrt().inv(), None
s2 = dot(E2, E2)
n2 = Iv.of(s2 / 10**60).sqrt().inv() * Iv.of(Q(1, 10**30))
AU = Q('149597870.7')
nu = Q('0.03395880413')
r23 = cube_root(nu * nu)             # nu^(2/3)
il = r23 * Iv.of(1 / AU)             # 1/l in 1/km
iV = (Iv.of(D['GM'][0]) * il).sqrt().inv()
unit = [(il, il), (iV, iV)]
Z = []
for vec, s in ((X, il), (U, iV)):
    for j in (0, 1): Z.append((Iv.of(dot(vec[j], E1)) * n1 * s, Iv.of(dot(vec[j], E2) / 10**30) * (n2 * Iv.of(10**30)) * s))
off = [dot(vec[j], C) for vec in (X, U) for j in (0, 1)]
nc = Iv.of(dot(C, C) / 10**30).sqrt().inv()
print('components orthogonal to the plane, left out: %.0f km, %.0f km, %.3f m/s, %.3f m/s' % tuple(float(Q((Iv.of(o / 10**15) * nc).a, ONE)) * (1 if i < 2 else 1000) for i, o in enumerate(off)))
# ---- e^(i t) with an error below 2^-190
S = 200
def expi(t):
    x = (t.numerator << S + 60) // (t.denominator << 12)   # t/2^12 in 2^-(S+60)
    W = S + 60
    c, s, term = 1 << W, 0, 1 << W
    for k in range(1, 60):
        term = term * x >> W
        term //= k
        q = k % 4
        if q == 0: c += term
        elif q == 1: s += term
        elif q == 2: c -= term
        else: s -= term
        if term == 0: break
    assert abs(t) < 8 and term in (0, -1)
    for _ in range(12): c, s = (c * c - s * s) >> W, (2 * c * s) >> W
    return c >> 60, s >> 60           # errors: 120 rounding steps * 2^12 * 2^-260 < 2^-200, final cut 2^-200
def powers(t, K):
    c, s = expi(t)
    out = [(1 << S, 0)]
    for k in range(K): out.append(((out[-1][0] * c - out[-1][1] * s) >> S, (out[-1][0] * s + out[-1][1] * c) >> S))
    out = [(a, -b) for a, b in out[:0:-1]] + out
    return [np.array([z[i] for z in out], object) for i in (0, 1)]
# each entry of the table for the power k has an error of at most 8 (k+1) 2^-200
tab = [powers(ang[a], box[a]) for a in range(3)]
c4, s4 = expi(ang[3])
sh = [2 * b + 1 for b in box]
K = []
for q in range(4):
    raw = np.frombuffer(f.read(16 * sh[0] * sh[1] * sh[2]), np.uint64).reshape(-1, 2)
    nz = np.flatnonzero(raw.any(1))
    A = np.zeros(len(raw), object)
    A[nz] = [(h << 64) + l for h, l in zip(raw[nz, 1].astype(np.int64).tolist(), raw[nz, 0].tolist())]
    l1 = int(abs(A).sum())
    A = A.reshape(-1, sh[2])
    r, s = A.dot(tab[2][0]), A.dot(tab[2][1])            # units 2^-(120+S)
    for a in (1, 0):
        r, s = (r >> S - 40).reshape(-1, sh[a]), (s >> S - 40).reshape(-1, sh[a])   # units 2^-160
        r, s = r.dot(tab[a][0]) - s.dot(tab[a][1]), r.dot(tab[a][1]) + s.dot(tab[a][0])
        r, s = np.atleast_1d(r) >> 40, np.atleast_1d(s) >> 40                      # units 2^-(120+S)
    r, s = int(r[0]) >> 80, int(s[0]) >> 80              # units 2^-240
    if q > 1: r, s = -s, r                               # velocities: factor i
    r, s = (r * c4 - s * s4) >> S, (r * s4 + s * c4) >> S
    # error: products of four table entries, each entry with error at most 8*110*2^-200 and size at most 1.001, times l1; cuts: at most 4*10^4 terms of 2^-160
    err = (l1 * 4 * 8 * 110 * 2 >> 120) + 1
    err = (err << P - S) + (4 * 10**4 << P - 159)
    K.append((Iv((r << P - 240) - err, (r << P - 240) + err), Iv((s << P - 240) - err, (s << P - 240) + err)))
out = []
for q in range(4):
    a, b = Z[q][0] - K[q][0], Z[q][1] - K[q][1]
    d = Iv(0, a.top()) * Iv(0, a.top()) + Iv(0, b.top()) * Iv(0, b.top())
    d = Iv(d.b, d.b).sqrt() * (il if q < 2 else iV).inv()
    out.append(Q(d.b, ONE) * (1 if q < 2 else 10**6))
fmt = lambda q: '%.4e' % (float(q) * (1 + 1e-9) * 1.0001)
print('state in the plane (units l, V):', *['%.17g %+.17gi' % tuple(float(Q(v.a, ONE)) for v in z) for z in Z])
print('distance from the torus point at most: Jupiter %s km, Saturn %s km; velocities %s, %s mm/s' % tuple(fmt(x) for x in out))
ball = float(Q((Iv.of(Q('1')) * il * iV.inv()).b, ONE)) * 1e6
D0 = max(float(out[0]), float(out[1]), float(out[2]) / (2.4825 * ball), float(out[3]) / ball) * (1 + 1e-6)
print('velocity ball for 1 km: %.8f and %.8f mm/s; the start lies in the set of starts of size %.6f km' % (2.4825 * ball, ball, D0))
print('RESULT start chain 1 distance %.6f km' % (D0 * (1 + 1e-6)))
