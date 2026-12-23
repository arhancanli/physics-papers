# The identity behind Lemma 3.2, in exact rational arithmetic (derivatives by dual numbers, pi replaced by random rationals c).
#   K=(m+4 c r^3 p)/(4 c r^3 (r-2m)),  k=4 c r^2 p K,  J=k_m-K_r+k K_p-K k_p,  Q=4 c r^3 p :
#   4 c r^4 (r-2m)^2 J = (m+Q)^2 + (r-2m)(4m+2Q).      Control: a polynomial that is wrong by m^2 must never match.
import random
from fractions import Fraction as F
class D:
    def __init__(s,a,b=0): s.a=F(a); s.b=F(b)
    def _c(o): return o if isinstance(o,D) else D(o)
    def __add__(s,o): o=D._c(o); return D(s.a+o.a,s.b+o.b)
    __radd__=__add__
    def __neg__(s): return D(-s.a,-s.b)
    def __sub__(s,o): return s+(-D._c(o))
    def __rsub__(s,o): return D._c(o)-s
    def __mul__(s,o): o=D._c(o); return D(s.a*o.a,s.a*o.b+s.b*o.a)
    __rmul__=__mul__
    def __truediv__(s,o): o=D._c(o); return D(s.a/o.a,(s.b*o.a-s.a*o.b)/o.a**2)
g=random.Random(5); ok=bad=0; q=lambda a=1:F(g.randint(a,99),g.randint(1,99))
for _ in range(2000):
    c,m=q(),q(); r=2*m+q(); p=q(0)
    K=lambda r,m,p:(m+4*c*r*r*r*p)/(4*c*r*r*r*(r-2*m)); k=lambda r,m,p:4*c*r*r*p*K(r,m,p)
    d=lambda f,i:f(*[D(v,1 if j==i else 0) for j,v in enumerate((r,m,p))]).b
    K0,k0=K(r,m,p),k(r,m,p); J=d(k,1)-d(K,0)+k0*d(K,2)-K0*d(k,2); Q=4*c*r**3*p; lhs=4*c*r**4*(r-2*m)**2*J; rhs=(m+Q)**2+(r-2*m)*(4*m+2*Q)
    ok+=lhs==rhs and rhs>0; bad+=lhs==rhs+m*m
print("identity holds at",ok,"of 2000 rational points; wrong polynomial matches at",bad)
print("RESULT check_algebra","OK" if ok==2000 and bad==0 else "FAIL")
