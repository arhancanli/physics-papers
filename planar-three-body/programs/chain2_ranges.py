"""Chain 2, check C8 by a second method: ranges of |x1|, |x2|, |x1-x2| and of the osculating a, e for all angles and the whole box of actions.

The functions f = |x1|^2, |x2|^2, 1/|x1-x2|, 1/a_j, |e_j|^2 are written as f = P + rest, P a trigonometric polynomial of low degree n, by exact
integer products with a radius (sup norm of everything cut off or rounded).  |e_j|^2 = 1 - h^2 (1/a_j)/GM, h the angular momentum per unit mass.
P is evaluated on a grid N in integer arithmetic (tables of cos and sin from ball arithmetic), and for a real trigonometric polynomial
max |P-c| <= prod 1/cos(pi n_i/N_i) * max over the grid |P-c|  (M. Riesz; in each variable N_i > 2 n_i).
No derivatives, no floating-point sums; nothing is shared with chain1_ranges.cpp except the input and the statement.

usage: python chain2_ranges.py family.bin N1,N2,N3 dx1 dx2 d12 (km) dv1 dv2 (units) [factor on the displacements] [factor on GM]
The last two arguments are controls.  Memory below 250 MB, less than a minute."""
import sys, math, itertools, numpy as np
from fractions import Fraction as Q
from flint import fmpz_poly, arb, ctx
ctx.prec = 100
B = 100
ONE = 1 << B
N = [int(x) for x in sys.argv[2].split(',')]
assert len(N) == 3 and all(q > 2 * n for q, n in zip(N, (24, 13, 8))), 'grid too coarse for Lemma 8'
dx1, dx2, d12, dv1, dv2 = [float(x) for x in sys.argv[3:8]]
fac = float(sys.argv[8]) if len(sys.argv) > 8 else 1.0
gm = Q(sys.argv[9]) if len(sys.argv) > 9 else Q(1)
BX = (40, 20, 10)  # working box of all functions
up = lambda q: -((-q.numerator) // q.denominator)
class Fun:
    """real coefficients a (integers, 2^-B) on the box BX, and a radius r (2^-B) in the sup norm"""
    def __init__(s, a, r=0): s.a, s.r = a, int(r)
    def norm(s): return int(abs(s.a).sum())
    def conj(s): return Fun(s.a[::-1, ::-1, ::-1], s.r)
    def __add__(s, o): return Fun(s.a + o.a, s.r + o.r)
    def __sub__(s, o): return Fun(s.a - o.a, s.r + o.r)
    def times(s, q):  # exact rational number q
        c = math.floor(q * ONE)
        return Fun((s.a * c) >> B, up(abs(q) * s.r) + s.norm() // ONE + 1 + s.a.size)
def product(f, g):
    W = [4 * b + 1 for b in BX]
    def poly(a):
        z = np.zeros((a.shape[0], W[1], W[2]), object)
        z[:, :a.shape[1], :a.shape[2]] = a
        return fmpz_poly(z.ravel().tolist())
    c = [int(x) for x in (poly(f.a) * poly(g.a)).coeffs()]
    z = np.zeros(W[0] * W[1] * W[2], object)
    z[:len(c)] = c
    z = z.reshape(W)
    inner = z[tuple(slice(b, 3 * b + 1) for b in BX)]
    tail = int(abs(z).sum()) - int(abs(inner).sum())
    r = f.norm() * g.r + g.norm() * f.r + f.r * g.r + tail
    return Fun(inner >> B, -((-r) >> B) + inner.size)
def real(f):  # real part: symmetric coefficients
    return Fun((f.a + f.a[::-1, ::-1, ::-1]) >> 1, f.r + f.a.size)
# ---------------- the torus
fh = open(sys.argv[1], 'rb')
rd = lambda n: [int.from_bytes(fh.read(16), 'little', signed=True) for _ in range(n)]
FB, cnt = [], 0
for d in range(4):
    q = rd(4)
    FB.append(q[:3])
    rd(4 * q[3])
    cnt += q[3]
rd(4 * cnt)
mu = [Q(x, 2**120) for x in rd(2)]
rd(2)
k = []
for c in range(4):
    sh = [2 * b + 1 for b in FB[0]]
    raw = np.frombuffer(fh.read(16 * int(np.prod(sh))), np.uint64).reshape(-1, 2)
    nz = np.flatnonzero(raw.any(1))
    a = np.zeros(len(raw), object)
    a[nz] = [(h << 64) + l for h, l in zip(raw[nz, 1].astype(np.int64).tolist(), raw[nz, 0].tolist())]
    a = a.reshape(sh)
    inner = a[tuple(slice(b - m, b + m + 1) for b, m in zip(FB[0], BX))]
    tail = int(abs(a).sum()) - int(abs(inner).sum())
    k.append(Fun(inner >> (120 - B), (tail >> (120 - B)) + 1 + inner.size))
x = k[:2] + [k[0] - k[1]]
cm = k[2].times(mu[0]) + k[3].times(mu[1])
z = [k[2] + cm, k[3] + cm]  # x_j' = i z_j
GM = [(1 + m) * gm for m in mu]
print('modes kept', BX, 'cut-off part of the torus at most %.1e' % (max(f.r for f in k) / ONE))
def inverse(s, f):
    """1/|f| from s=|f|^2: a polynomial v near 1/|f|; v^2 s = 1+h, 1/|f| = v (1+h)^(-1/2)"""
    G = (160, 80, 40)
    g = np.zeros(G)
    ii = np.ix_(*[np.arange(-b, b + 1) % n for b, n in zip(BX, G)])
    g[ii] = (f.a / float(ONE)).astype(float)
    w = np.fft.ifftn(1 / abs(np.fft.fftn(g))).real[ii]  # only a guess
    w = w + w[::-1, ::-1, ::-1]
    v = Fun(np.array([math.floor(math.ldexp(t, B - 1)) for t in w.ravel().tolist()], object).reshape(w.shape))
    h = product(product(v, v), s)
    h.a = h.a.copy()
    h.a[BX] -= ONE
    eta = Q(h.norm() + h.r, ONE)
    assert eta < Q(1, 2) and int(v.a.sum()) > 0, 'no inverse'
    v.r = up((v.norm() + 0) * (eta / 2 + eta**2))  # (1-t)^(-1/2)-1 <= t/2+t^2 for t <= 1/2
    return v, float(eta)
sq = [real(product(f, f.conj())) for f in x]
inv, eta = zip(*[inverse(s, f) for s, f in zip(sq, x)])
print('|v^2 s - 1| at most', ' '.join('%.1e' % e for e in eta))
fun, names = [sq[0], sq[1], inv[2]], ['|x1| au', '|x2| au', '|x1-x2| au']
vmax = []
for j in (0, 1):
    v2 = real(product(z[j], z[j].conj()))
    vmax.append(v2)
    ia = inv[j].times(Q(2)) - v2.times(1 / GM[j])
    h = real(product(x[j].conj(), z[j]))  # Im(conj(x) i z)
    e2 = product(real(product(h, h)), ia).times(-1 / GM[j])
    e2.a = e2.a.copy()
    e2.a[BX] += ONE
    fun += [ia, real(e2)]
    names += ['a_%s au' % 'JS'[j], 'e_%s' % 'JS'[j]]
# ---------------- grid
CB, TB = 30, 29
def table(n, m):
    c, s = [], []
    for i in range(n):
        for t in range(-m, m + 1):
            y = arb(2 * i * t) / n
            c.append(round(float((y.cos_pi() * 2**TB).mid())))
            s.append(round(float((y.sin_pi() * 2**TB).mid())))
    return [np.array(q, np.int64).reshape(n, 2 * m + 1) for q in (c, s)]
def extremes(f):
    a = abs(f.a)
    tot = int(a.sum())
    amp = (tot - int(a[BX])) / ONE
    best = None
    for n in itertools.product(range(4, 25, 2), range(3, 14, 2), range(2, 9, 2)):
        inn = tuple(slice(b - m, b + m + 1) for b, m in zip(BX, n))
        t = (tot - int(a[inn].sum()) + f.r) / ONE
        F = 1 / math.prod(math.cos(math.pi * m / q) for m, q in zip(n, N))
        cost = (F - 1) * amp + 2 * t
        if best is None or cost < best[0]: best = (cost, n, t, F, inn)
    _, n, t, F, inn = best
    p = (f.a[inn] >> (B - CB)).astype(np.int64)
    l1 = float(abs(p).sum() + p.size) / 2.0**CB
    assert l1 < 5  # no overflow: 1.5 * 5 * 2^59 < 2^63
    err = p.size * 2.0**-CB + 8 * (3 * l1 * 2.0**-TB + ((2 * n[1] + 1) * (2 * n[2] + 1) + 2 * n[2] + 2) * 2.0**-CB)
    (c1, s1), (c2, s2), (c3, s3) = [table(q, m) for q, m in zip(N, n)]
    half = N[0] // 2 + 1  # f(-theta) = f(theta)
    q = p.reshape(p.shape[0], -1)
    A, D = (c1[:half] @ q) >> TB, (s1[:half] @ q) >> TB
    lo, hi = 1 << 62, -(1 << 62)
    for g in range(half):
        re, im = A[g].reshape(p.shape[1:]), D[g].reshape(p.shape[1:])
        re, im = (c2 @ re - s2 @ im) >> TB, (c2 @ im + s2 @ re) >> TB
        w = (re @ c3.T - im @ s3.T) >> TB
        lo, hi = min(lo, int(w.min())), max(hi, int(w.max()))
    lo, hi = lo / 2.0**CB, hi / 2.0**CB
    c, hw = (lo + hi) / 2, ((hi - lo) / 2 + err) * F * (1 + 1e-9) + t * (1 + 1e-9) + 1e-12
    return lo, hi, c - hw, c + hw, n, t, F
n2 = 0.03395880413
LEN = n2**(-2 / 3)
KM = 149597870.7 * LEN
dx = [d / KM * fac * (1 + 1e-6) for d in (dx1, dx2, d12)]
dv = [dv1 * fac * 1.002 + dv2 * fac * 1e-3, dv2 * fac * 1.002 + dv1 * fac * 1e-3]  # of x_j'
PR = [(4.88, 5.53), (8.71, 10.38), (3.64, 99), (5.19, 5.22), (.022, .062), (9.48, 9.62), (.007, .092)]
rng, good = [], True
root = lambda t: max(t, 0.0)**.5
for i, f in enumerate(fun):
    lo, hi, a, b, n, t, F = extremes(f)
    if i < 2:
        g, r = (LEN * root(lo), LEN * root(hi)), (LEN * (root(a) - dx[i]), LEN * (root(b) + dx[i]))
        rng.append((root(a), root(b)))
    elif i == 2: g, r = (LEN / hi, LEN / lo), (LEN * (1 / b - dx[2]), LEN * (1 / a + dx[2]) if a > 0 else 99.)
    else:
        j = (i - 3) // 2
        r0, r1 = rng[j]
        V = root((vmax[j].norm() + vmax[j].r) / ONE) * (1 + 1e-9)
        G = float(GM[j])
        if i in (3, 5):
            d = (2 * dx[j] / (r0 * (r0 - dx[j])) + (2 * V + dv[j]) * dv[j] / G) * (1 + 1e-9) if dx[j] < r0 / 2 else 9.
            g, r = (LEN / hi, LEN / lo), (LEN / (b + d), LEN / (a - d) if a > d else 99.)
        else:
            dh = dx[j] * V + (r1 + dx[j]) * dv[j]
            d = ((dv[j] * r1 * V + (V + dv[j]) * dh) / G + 2 * dx[j] / r0) * (1 + 1e-9)
            g, r = (root(lo), root(hi)), (root(a) - d, root(b) + d)
    r = (r[0] * (1 - 1e-9), r[1] * (1 + 1e-9))
    ok = PR[i][0] <= r[0] and r[1] <= PR[i][1]
    good = good and ok
    print('%-11s enclosed in [%.6f, %.6f]  grid values [%.6f, %.6f]  printed [%g, %g] %s  (degree %s, rest %.1e, factor %.4f)' % (names[i], *r, *g, *PR[i], 'inside' if ok else 'NOT INSIDE', n, t, F))
print('RESULT C8 second method %s, grid %s, displacement factor %g, GM factor %s' % ('PASS' if good else 'FAIL', N, fac, gm))
