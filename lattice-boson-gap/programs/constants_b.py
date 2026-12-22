# Program B: checks every line of table.txt with its own fixed-point interval arithmetic (integers only, scale 2^-240).
# It shares no code with program A and uses the dual theta series:  theta(x) = 2x (sum over n of exp(-2 pi x n^2))^2.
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
    s = Fraction(0); k = 0; prev = None
    while True:
        prev = s; s += Fraction((-1)**k, (2*k+1)*m**(2*k+1)); k += 1
        if m**(2*k+1) > 1 << (B+8): return hull(c(prev), c(s))
PI = 16*atan_inv(5)-4*atan_inv(239)
def exp_neg(x):                                # exp(-x) for an interval x >= 0
    assert x.lo >= 0; m = 0
    while x.hi >> m > ONE: m += 1
    def point(y, up):                          # y in [0,1] as an integer over 2^(B+m); alternating series, exact rounding outwards
        t = I(y >> m, -((-y) >> m)); term = c(1); s = c(1); k = 1; last = s
        while term.hi > 1:
            term = term*t*c(Fraction(1, k)); last = s; s = s-term if k % 2 else s+term; k += 1
        r = hull(last, s)
        for _ in range(m): r = r*r
        return r.hi if up else r.lo
    return I(max(point(x.hi, False), 0), point(x.lo, True))
def theta(x):
    q = exp_neg(2*PI*x); s = c(1); M = 40; p = c(1); step = q; q2 = q*q   # q^(n^2) by q^(2n-1)
    for n in range(1, M+1): p = p*step; step = step*q2; s = s+2*p
    s = s+hull(c(0), 2*p*step*(1-q).inv()); return 2*x*s*s
def low(x): return 2-theta(x)
def tau(x): t = theta(x); return t/(2-t)-1
def total(gam, phi, coeffs):
    b = low(1-phi)/(1-phi); s = c(1)
    for i, a in enumerate(coeffs, 1): s = s+a*Fraction(1, i)
    return gam, (gam.inv()+s/b).inv(), b/s
def laughlin(f, D):
    phi = c(f); t = tau(phi); top = D-t
    if top.lo <= 0 or low(2*phi).lo <= 0: return None
    # g_- = 2 - theta, g_+ = theta = g_- (1 + tau)
    g = low(phi); gam = phi*Fraction(1, 2)*low(2*phi)*top/(g*g*(1+t))
    return total(gam, phi, [2/Fraction(f)+(2+4*Fraction(f))*gam.inv(), (1-phi)/gam])
def sig(t):                                    # closed form: the maximum over n is 4 - (4/3)(1+tau)^-4 when (1+tau)^4 <= 2
    u = 1+t; T = u*u*u*u; assert c(1).lo <= T.hi and T.hi <= 2*ONE
    m = 4-Fraction(4, 3)*T.inv(); return 9*m*t*u+t*(2+t*(3+t))
def moore_read(f, D):
    phi = c(f); t = tau(phi); top = D-sig(t)
    if top.lo <= 0 or low(3*phi).lo <= 0: return None
    g = low(phi); gam = phi*phi*Fraction(1, 3)*low(3*phi)*top/((1+t)*g*g*g); r = gam.inv(); f = Fraction(f); b = 1-f
    return total(gam, phi, [Fraction(9, 5)/f+(Fraction(108, 5)*f+90*f*f)*r, b*(Fraction(18, 25)/f**2)+b*(Fraction(216, 25)+Fraction(72, 5)*f)*r, b*b*r])
def nonneg_on_integers(p, start):              # polynomial p (coefficients from the constant term), all integers n >= start
    lead = p[-1]; assert lead > 0
    N = start+1+int(sum(abs(x) for x in p[:-1])/lead)          # beyond the Cauchy bound the sign is that of the leading term
    return all(sum(a*n**i for i, a in enumerate(p)) >= 0 for n in range(start, max(N, 1)+1))
def mul(p, q):
    r = [Fraction(0)]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q): r[i+j] += a*b
    return r
def lin(a, p, b, q):
    n = max(len(p), len(q)); p = p+[0]*(n-len(p)); q = q+[0]*(n-len(q)); return [Fraction(a)*x+Fraction(b)*y for x, y in zip(p, q)]
def roots(*r):
    p = [Fraction(1)]
    for x in r: p = mul(p, [Fraction(-x), Fraction(1)])
    return p
def integer(name, a, b):                       # after division by the common falling factorial, which is >= 0
    if name == 'one': return nonneg_on_integers(lin(1, lin(a, roots(2, 3), b, [Fraction(1)]), -1, roots(2)), 2)
    if name == 'two': return nonneg_on_integers(lin(1, lin(a, roots(0, 1, 2), b, [Fraction(1)]), -1, roots(0)), 0)
    if name == 'three': return nonneg_on_integers(lin(1, lin(a, roots(3, 4, 5), b, [Fraction(1)]), -1, roots(1, 2)), 3)
    if name == 'four': return nonneg_on_integers(lin(1, lin(a, roots(3, 4, 5), b, [Fraction(1)]), -1, roots(2)), 3)
def show(v): return '%.7e' % (v/ONE)
n = refused = 0
for raw in open(sys.argv[1]):
    a = raw.partition('#')[0].split()
    if not a: continue
    n += 1; F = [Fraction(z) if z[0].isdigit() else z for z in a[1:]]; ok = False; say = 'no bound'
    if a[0] == 'two' or a[0] == 'three':
        v = (laughlin if a[0] == 'two' else moore_read)(F[0], F[1])
        if v: x = v[('proj', 'full', 'hard').index(F[2])]; ok = x.lo >= c(F[3]).hi; say = show(x.lo)
    elif a[0] == 'tau<': x = tau(c(F[0])); ok = x.hi < c(F[1]).lo; say = show(x.hi)
    elif a[0] == 'sig<': x = sig(tau(c(F[0]))); ok = x.hi < min(c(F[1]).lo, c(Fraction('0.05205')).lo); say = show(x.hi)
    elif a[0] == 'low>': x = low(c(F[0])); ok = x.lo > c(F[1]).hi; say = show(x.lo)
    elif a[0] == 'eps': d = F[1]*exp_neg(PI*Fraction(1, 2)); x = 2*d/(1-d); ok = x.hi < c(F[0]).lo; say = show(x.hi)
    elif a[0] == 'ineq': ok = integer(F[0], F[1], F[2]); say = 'all integers'
    refused += not ok; print(('ok      ' if ok else 'REFUSED ')+' '.join(a)+' | '+say)
print('RESULT B '+('OK %d of %d' % (n, n) if not refused else 'REFUSED %d of %d' % (refused, n))); sys.exit(1 if refused else 0)
