# Program B: checks every line of table.txt with its own fixed-point interval arithmetic (integers only, scale 2^-240).
# It shares no code with program A. It sums the Gaussian series through Poisson's formula: sum exp(-pi t n^2) = t^(-1/2) sum exp(-pi n^2/t),
# and never takes a square root, because only squares of these sums occur.
# usage: python3 -I constants_b.py table.txt      last line: RESULT B OK n of n   or   RESULT B REFUSED ...
import sys
from fractions import Fraction
B = 240; ONE = 1 << B
class I:                                       # the interval [lo, hi]/2^B
    __slots__ = ('lo', 'hi')
    def __init__(s, lo, hi): assert lo <= hi; s.lo = lo; s.hi = hi
    def __add__(s, o): o = c(o); return I(s.lo+o.lo, s.hi+o.hi)
    def __sub__(s, o): o = c(o); return I(s.lo-o.hi, s.hi-o.lo)
    def __mul__(s, o):
        o = c(o); p = (s.lo*o.lo, s.lo*o.hi, s.hi*o.lo, s.hi*o.hi); return I(min(p) >> B, -((-max(p)) >> B))
    def inv(s): assert s.lo > 0; return I(ONE*ONE//s.hi, -((-ONE*ONE)//s.lo))
    def __truediv__(s, o): return s*c(o).inv()
    __radd__ = __add__; __rmul__ = __mul__
    def __rsub__(s, o): return c(o)-s
def c(x):
    if isinstance(x, I): return x
    x = Fraction(x); return I((x.numerator << B)//x.denominator, -((-x.numerator << B)//x.denominator))
def hull(a, b): return I(min(a.lo, b.lo), max(a.hi, b.hi))
def atan_inv(m):                               # arctan(1/m): two consecutive partial sums of the alternating series
    s = Fraction(0); k = 0
    while True:
        prev = s; s += Fraction((-1)**k, (2*k+1)*m**(2*k+1)); k += 1
        if m**(2*k+1) > 1 << (B+8): return hull(c(prev), c(s))
PI = 16*atan_inv(5)-4*atan_inv(239)
def exp_neg(x):                                # exp(-x) for an interval x >= 0
    assert x.lo >= 0; m = 0
    while x.hi >> m > ONE: m += 1
    def point(y, up):                          # y in [0,1] as an integer over 2^(B+m); alternating series, rounding outwards
        t = I(y >> m, -((-y) >> m)); term = c(1); s = c(1); k = 1; last = s
        while term.hi > 1:
            term = term*t*c(Fraction(1, k)); last = s; s = s-term if k % 2 else s+term; k += 1
        r = hull(last, s)
        for _ in range(m): r = r*r
        return r.hi if up else r.lo
    return I(max(point(x.hi, False), 0), point(x.lo, True))
def square_sum(t):                             # (sum over n of exp(-pi t n^2))^2 = (1/t) (sum over n of exp(-pi n^2/t))^2, t rational
    q = exp_neg(PI*c(1/Fraction(t))); s = c(1); p = c(1); step = q; q2 = q*q; n = 0
    while n < 8 or p.hi > 1 << 20: p = p*step; step = step*q2; s = s+2*p; n += 1
    s = s+hull(c(0), 2*p*step*(1-q).inv()); return s*s*(1/Fraction(t))
def low(x): return 2-square_sum(1/(2*Fraction(x)))
def tau(x): g = low(x); return (2-g)/g-1
def images(j, s): return square_sum(Fraction(s)/j)                     # 1 + zeta_j
def periodised(s, D, mu):                                              # Theorem 2.4
    a, b = images(2, s), images(4, s); half = 32*mu*b*exp_neg(c(1))/(3*(2-a))
    if (Fraction(3, 4)/(1+mu)+half).hi > ONE: return None
    return 2-b-Fraction(3, 2)*(1-D)*square_sum(mu*s)-Fraction(64)*mu/(3+8*mu)*a
def spread(f, L): s = f*L*L; return images(2, s)*exp_neg(PI*L*Fraction(1, 8))/low(2*f)+(images(8, s)-1)/low(f)
def bounds(f, L, DT):                                                  # Theorem 2.3
    a, g = low(2*f), low(f); top = DT-images(4, f*L*L)*tau(f)
    if top.lo <= 0 or a.lo <= 0: return None
    d = spread(f, L)
    if d.hi >= ONE: return None
    gam = f/2*a*top/(g*(2-g)); r = gam.inv(); pm, pp = f*(1-d), f*(1+d); beta = low(1-f)/(1-f)
    total = 1+2*pm.inv()+(2*(1+d)/(1-d)+4*pp)*r+Fraction(1, 2)*(1-pm)*r
    return {'proj': gam, 'full': (r+total/beta).inv(), 'hard': beta/total}
def show(v): return '%.7e' % (v/ONE)
n = refused = 0
for raw in open(sys.argv[1]):
    a = raw.partition('#')[0].split()
    if not a: continue
    n += 1; F = [Fraction(z) if z[0].isdigit() else z for z in a[1:]]; ok = False; say = 'no bound'; key = a[0]
    if key == 'torus':
        r = bounds(F[0], F[1], F[2])
        if r: ok = r[F[3]].lo >= c(F[4]).hi; say = show(r[F[3]].lo)
    elif key == 'plane':
        d = periodised(F[0]*F[1]**2, F[2], F[3]); r = bounds(F[0], F[1], I(d.lo, d.lo)) if d else None
        if r: ok = r[F[4]].lo >= c(F[5]).hi; say = show(r[F[4]].lo)
    elif key == 'lens':
        d = periodised(F[0], F[1], F[2])
        if d: ok = d.lo >= c(F[3]).hi; say = show(d.lo)
    elif key == 'low>': x = low(F[0]); ok = x.lo > c(F[1]).hi; say = show(x.lo)
    elif key == 'side>': x = PI*F[0]*F[1]**2/F[2]**2; ok = x.lo >= ONE; say = show(x.lo)
    elif key == 'tau<': x = tau(F[0]); ok = x.hi < c(F[1]).lo; say = show(x.hi)
    elif key == 'dev<': x = spread(F[0], F[1]); ok = x.hi < c(F[2]).lo; say = show(x.hi)
    elif key == 'devall<': x = images(2, F[2])/low(2*F[0])*exp_neg(Fraction(F[1], 8)*PI)+(images(8, F[2])-1)/low(F[0]); ok = x.hi < c(F[3]).lo; say = show(x.hi)
    elif key == 'tauall<': x = tau(F[0])*images(4, F[1]); ok = x.hi < c(F[2]).lo; say = show(x.hi)
    else: say = 'unknown line'
    refused += not ok; print(('ok      ' if ok else 'REFUSED ')+' '.join(a)+' | '+say)
print('RESULT B '+('OK %d of %d' % (n, n) if not refused else 'REFUSED %d of %d' % (refused, n))); sys.exit(1 if refused else 0)
