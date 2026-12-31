"""Exact rational arithmetic for the algebra of the densities s', r', t'. With k = (y - 1/y)/2, W = (y + 1/y)/2 (so W^2 = 1 + k^2) all functions are rational in y;
an identity between rational functions of degree below 200 that holds at 400 points is an identity. Series: [a0, a1, a2] in the expansion variable, each a polynomial in c."""
from fractions import Fraction as Q
def pm(a, b):
    r = [Q(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] += x*y
    return r
def pa(a, b): n = max(len(a), len(b)); return [(a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0) for i in range(n)]
class J:
    def __init__(s, *a): s.a = [list(map(Q, x)) if isinstance(x, (list, tuple)) else [Q(x)] for x in a]+[[Q(0)]]*(3-len(a))
    def __add__(s, o): o = o if isinstance(o, J) else J(o); return J(*[pa(x, y) for x, y in zip(s.a, o.a)])
    def __mul__(s, o): o = o if isinstance(o, J) else J(o); a, b = s.a, o.a; return J(pm(a[0], b[0]), pa(pm(a[0], b[1]), pm(a[1], b[0])), pa(pa(pm(a[0], b[2]), pm(a[1], b[1])), pm(a[2], b[0])))
    __radd__ = __add__; __rmul__ = __mul__
    def __neg__(s): return s*(-1)
    def __sub__(s, o): return s+(-o if isinstance(o, J) else -Q(o))
    def inv(s): b = 1/s.a[0][0]; assert not any(s.a[0][1:]); d = J(0, s.a[1], s.a[2])*b; return (J(1)-d+d*d)*b
    def sqrt(s, r): assert r*r == s.a[0][0] and not any(s.a[0][1:]); d = J(0, s.a[1], s.a[2])*(1/(r*r)); return (J(1)+d*Q(1, 2)-d*d*Q(1, 8))*r
half = lambda a: sum(x/(j+1) for j, x in enumerate(a) if j % 2 == 0)      # (1/2) int_{-1}^{1} dc
points = [Q(3*n+7, 3*n+5) if n % 2 else Q(n+3, 2) for n in range(400)]
kw = lambda y: ((y-1/y)/2, (y+1/y)/2)
def density(k, w):   # (1/2 pi)^{-1} times the integrand I(p,k) of a plane wave as a series in p; p = [0, 1], c = polynomial variable
    p = J(0, 1); pc = J(0, [0, 1]); E = J(1, 0, Q(1, 2)); W = (J(w*w)+p*p-pc*(2*k)).sqrt(w); x = pc*k
    N = E*2+(J(1)+W.inv()*k)*(-(pc*pc)*2+x*2-2)*E.inv(); den = (W+k)*(W+k)-E*E; return -(N*den.inv()*k)+(p*p-x+1)*(E*W).inv()
