"""Program B for Lemma 3.5: the same constants by exact integer arithmetic, cells grouped by shells.   python infrared_integer.py [control]
Units 2^-48, directed rounding.  For d=3 the pair sums of two cosines are first sorted into 4096 classes, each class represented by its largest value."""
import sys, math
from fractions import Fraction as Q
B = 48; ONE = 1 << B
CASES = [("a", 2, Q(0), Q(7, 20), Q(0)), ("b", 2, Q(1, 10), Q(2, 5), Q(0)), ("c", 3, Q(0), Q(1, 4), Q(0)), ("d", 3, Q(1, 10), Q(3, 10), Q(0)), ("e", 3, Q(99, 100), Q(1, 2), Q(0)), ("f", 3, Q(1, 10), Q(3, 10), Q(1, 5))]
NEED = dict(a=Q(32, 1000), b=Q(17, 1000), c=Q(13, 100), d=Q(115, 1000), e=Q(43, 1000), f=Q(4, 100)); N = {2: 1200, 3: 300}
PIlo, PIhi = Q(314159265358979, 10 ** 14), Q(314159265358980, 10 ** 14); LN2 = Q(6931471806, 10 ** 10)
fl = lambda x: math.floor(Q(x) * ONE); ce = lambda x: math.ceil(Q(x) * ONE)
def cos_up(x):                          # upper bound of cos on the integer grid; x rational in [0,3.2]
    X = math.floor(x * (1 << 80)); t = s = 1 << 80; k = 0
    while k < 25: k += 1; t = -((t * X >> 80) * X >> 80) // ((2 * k - 1) * 2 * k); s += t
    return (s >> 32) + 2
def root_up(q): n = 1 << 60; return Q(math.isqrt(math.ceil(q * n * n)) + 1, n)
def classes(d):
    n = N[d]; c = [cos_up(PIlo * i / n) for i in range(n)]; cnt = {}
    if d == 2:
        for i in range(n):
            for j in range(i, n): cnt[c[i] + c[j]] = cnt.get(c[i] + c[j], 0) + (1 if i == j else 2)
        cnt[2 * c[0]] -= 1; return n, cnt
    st = ONE >> 10; pair = {}
    for i in range(n):
        for j in range(i, n): v = -(-(c[i] + c[j]) // st) * st if i + j > 24 else c[i] + c[j]; pair[v] = pair.get(v, 0) + (1 if i == j else 2)
    for v, m in pair.items():
        for x in c: cnt[v + x] = cnt.get(v + x, 0) + m
    cnt[3 * c[0]] -= 1; return n, cnt
CL = {d: classes(d) for d in (2, 3)}
def sums(d, D, s):
    n, cnt = CL[d]; h = PIhi / n; I = W = 0; S = ce(s); D1 = ce(1 + D)
    for g, m in cnt.items():
        if m == 0: continue
        G = -(-g // d); f = S + G
        if f <= 0: continue
        e = ONE - G; assert e > 0; K = max(-(-D1 * (ONE + G) // ONE), e); q = -(-(K << B) // e)
        I += m * f * (math.isqrt(q << B) + 1); W += m * -(-(f << B) // e)
    vol = (h / PIlo) ** d; k2 = 1 - h * h / 12                              # (sin(h/2)/(h/2))^2 >= 1-h^2/12
    I0 = (1 + s) * root_up((1 + D) * d / k2) * h ** (d - 1) * (Q(17628, 10000) if d == 2 else Q(121, 100)) / PIlo ** d
    return Q(I, 2 * ONE * ONE) * vol + I0, (Q(W, 2 * d * ONE) * vol + (1 + s) / k2 * h * Q(195, 100) / PIlo ** 3 if d == 3 else Q(0))
for nm, d, D, s, tau in CASES:
    I, W = sums(d, D, s); I = I * Q(11, 10) if len(sys.argv) > 1 else I; r = (Q(1, 4) - tau * LN2 / d) / (2 + D)
    low = r - root_up(r) * I if 4 * r > I * I else -I * I / 4       # minimum of x^2 - x I over x >= sqrt(r)
    m2 = 2 * (s / 4 + low - tau * W) / (1 + s); print("case %s: d=%d I<=%.5f W<=%.5f  m2 >= %.5f  need %.3f" % (nm, d, I, W, m2, NEED[nm]))
    if not m2 > NEED[nm]: print("REFUSED"); sys.exit(1)
print("RESULT B OK")
