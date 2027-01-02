# The two numbers of the theorem and its condition, in exact integer arithmetic.
#   g   >= 3.0722                      energy gained per unit by the undoped magnet (trial state, any V_c)
#   g_2 <= 2.8472 * (1+2v^2/3)^(1/2)   the same for a film of two layers
# Floating point is used only to FIND an integer vector u; every inequality is then checked with integers.
# A unit has the states s,1,2,3 (numbers 0..3). M = sum_a n_a(x) n_a(y) has only entries 0 and 1:
#   ss <-> aa,  sa <-> as   (a = 1,2,3).
import sys, resource, numpy as np
from fractions import Fraction as F
from itertools import product

def add_bond(out, u, i, j, w):
    """out += w * M_ij u ; u, out are arrays with one axis of length 4 per unit"""
    n = u.ndim
    def at(a, b):
        t = [slice(None)] * n; t[i] = a; t[j] = b; return tuple(t)
    for a in (1, 2, 3):
        out[at(0, 0)] += w * u[at(a, a)]
        out[at(a, a)] += w * u[at(0, 0)]
        out[at(0, a)] += w * u[at(a, 0)]
        out[at(a, 0)] += w * u[at(0, a)]

def field(u, i, a):
    """n_a at unit i"""
    n = u.ndim; out = np.zeros_like(u); t = [slice(None)] * n; r = [slice(None)] * n; t[i] = 0; r[i] = a
    out[tuple(t)] = u[tuple(r)]; out[tuple(r)] = u[tuple(t)]; return out

ok = True
def check(name, good, text=""):
    global ok; ok &= bool(good); print(("ok    " if good else "FAIL  ") + name, text, flush=True)

# ---- 1. g from below: product of cubes of 8 units
V = list(product((0, 1), repeat=3)); num = {p: k for k, p in enumerate(V)}
def flip(p, d): q = list(p); q[d] ^= 1; return tuple(q)
inner = [(num[p], num[flip(p, d)]) for p in V for d in range(3) if p[d] == 0]      # 12 bonds inside; the 12 bonds per cube to the next cubes join the same pairs of numbers
u = np.zeros((4,) * 8); u[(0,) * 8] = 1.0; m = 0.8
for it in range(260):
    o = 1.5 * u
    for i, j in inner: add_bond(o, u, i, j, 1.0)
    for i in range(8): o += 3 * m * field(u, i, 3)
    u = o / np.linalg.norm(o)
    m = sum(float((u * field(u, i, 3)).sum()) for i in range(8)) / 8
U = np.rint(u / u.max() * 2 ** 19).astype(np.int64)
N = int((U * U).sum())
o = np.zeros_like(U)
for i, j in inner: add_bond(o, U, i, j, 1)
inside = int((U * o).sum())
mean = {(i, a): int((U * field(U, i, a)).sum()) for i in range(8) for a in (1, 2, 3)}
between = sum(mean[i, a] * mean[j, a] for i, j in inner for a in (1, 2, 3))
g_low = F(inside * N + between, N * N) / 8                                            # = - energy per unit of the trial state
print("trial state: -energy per unit = %.7f, <n_3> = %.5f" % (float(g_low), mean[0, 3] / N))
check("g >= 3.0722 (exact fraction)", g_low >= F(30722, 10000))
check("control: g >= 3.0724 is NOT shown by this state", not g_low >= F(30724, 10000))

# ---- 2. g_2 from above: -H(film) = sum over columns of A, cluster of 5 columns x 2 layers, u > 0: top(A) <= max (Au)_i/u_i
# units 0..4 lower layer (0 = centre), 5..9 upper layer; weights times 400: in-plane 1/2, centre rung .87, outer rungs .0325
W = [(0, k, 200) for k in range(1, 5)] + [(5, 5 + k, 200) for k in range(1, 5)] + [(0, 5, 348)] + [(k, 5 + k, 13) for k in range(1, 5)]
plane = sum(w for i, j, w in W if (i < 5) == (j < 5)); rung = sum(w for i, j, w in W if (i < 5) != (j < 5))
check("the clusters give every bond the weight 1", plane == 4 * 400 and rung == 400)   # per column: 4 bonds in the two planes, 1 rung
u = np.ones((4,) * 10)
for it in range(int(sys.argv[1]) if len(sys.argv) > 1 else 330):
    o = 2.2 * u
    for i, j, w in W: add_bond(o, u, i, j, w / 400)
    u = o; u /= u.max()
# the configurations fall into classes that A does not connect (colours are made and removed in pairs); each class gets its own scale
lab = np.arange(u.size, dtype=np.int32).reshape(u.shape)
def lower(lab, i, j):
    def at(a, b):
        t = [slice(None)] * 10; t[i] = a; t[j] = b; return tuple(t)
    for a in (1, 2, 3):
        for p, q in ((at(0, 0), at(a, a)), (at(0, a), at(a, 0))):
            z = np.minimum(lab[p], lab[q]); lab[p] = z; lab[q] = z
while True:
    before = int(lab.sum(dtype=np.int64))
    for i, j, w in W: lower(lab, i, j)
    if int(lab.sum(dtype=np.int64)) == before: break
big = np.zeros(u.size); np.maximum.at(big, lab.ravel(), u.ravel())
print("classes: %d" % len(np.unique(lab)))
U = np.maximum(np.rint(u / big[lab] * 2 ** 40), 1).astype(np.int64); del u, o, lab, big
o = np.zeros_like(U)
for i, j, w in W: add_bond(o, U, i, j, w)                                             # below 2^40 * 6000 < 2^53, times 25 below 2^58
top = lambda p: bool((25 * o <= p * U).all())                                         # 400 A u <= (p/25) u, i.e. top(A) <= p/10000, g_2 = top/2
print("largest ratio (Au)_i/u_i / 2 = %.7f, smallest entry of u: %d, states %d" % (float((o / U).max()) / 800, int(U.min()), U.size))
check("g_2 <= 2.8472 at V_c = 0 (integers)", U.min() >= 1 and top(56944))
check("control: 2.8470 is NOT shown by this vector", not top(56940))

# ---- 3. the condition v' <= sigma at v = 1/15 and v = 1/73, with fractions. sqrt_up / sqrt_down: rational bounds of a root
from math import isqrt
def sqrt_down(x, k=10 ** 12): return F(isqrt((x.numerator * k * k) // x.denominator), k)
def sqrt_up(x, k=10 ** 12): return sqrt_down(x, k) + F(1, k)
def margin(v, g, s):
    """sigma - v' from below for constants g <= g_L, s <= s*; sigma = s/6, a = g-s, b = 6v, kappa^2 = a^2-2ab, v' = 2av/(a+kappa)"""
    a = g - s; k2 = a * a - 12 * a * v
    if s <= 0 or k2 <= 0: return F(-1)
    return s / 6 - 2 * a * v / (a + sqrt_down(k2))
def s_star(v, g, g2):
    """lower bound of min(s(1), s(2)) for given g <= g_L and g2 >= g_2(v)"""
    return min(g - sqrt_up(24 + 8 * v * v) / 2, 2 * (g - g2))
v = F(1, 15); g2 = F(28472, 10000) * sqrt_up(1 + 2 * v * v / 3); s = s_star(v, F(30722, 10000), g2)
t = margin(v, F(30722, 10000), s)
print("v = 1/15: s' = %.5f, sigma = %.6f, v' = %.6f, sigma-v' = %.6f" % (float(s), float(s / 6), float(s / 6 - t), float(t)))
check("condition at V_c = V_s/15 with t = .0008", t >= F(8, 10000))
vh = F(1, 73); sh = s_star(vh, F(3), sqrt_up(35 + 10 * vh * vh) / 2); th = margin(vh, F(3), sh)
print("v = 1/73 by hand: s' = %.6f, sigma-v' = %.7f" % (float(sh), float(th)))
check("condition at V_c = V_s/73 without any computed energy, t = .00006", th >= F(6, 100000))
w = F(1, 12); check("control: the condition is broken at V_c = V_s/12", margin(w, F(30722, 10000), s_star(w, F(30722, 10000), F(28472, 10000) * sqrt_up(1 + 2 * w * w / 3))) < 0)
check("control: and at V_s/15 with the star bound sqrt(35)/2 in place of 2.8472", margin(v, F(30722, 10000), s_star(v, F(30722, 10000), sqrt_up(35 + 10 * v * v) / 2)) < 0)
check("other side: 6 V_c > |e_0| for V_c >= .6031 V_s (36 v^2 > 12 + 3 v^2)", 33 * F(6031, 10000) ** 2 > 12 and not 33 * F(6030, 10000) ** 2 > 12)
mem = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (2 ** 20 if sys.platform == "darwin" else 2 ** 10)
print("peak memory %.0f MB" % mem)
print("ALL OK" if ok else "FAILED"); sys.exit(0 if ok else 1)
