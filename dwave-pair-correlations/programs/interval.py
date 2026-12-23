# Interval arithmetic in double precision for programs A.  Only + - * / and sqrt of IEEE 754 (round to nearest) are used, and every single result is
# widened by one unit in the last place.  arccos, cos and cube roots come from series with remainder or from a check by multiplication.
import math
from fractions import Fraction as Fr
import numpy as np
INF=np.inf; dn=lambda x:np.nextafter(x,-INF); up=lambda x:np.nextafter(x,INF)
class I:                                                              # interval (or array of intervals)
    __array_ufunc__=None
    def __init__(s,l,h=None): s.l=np.asarray(l,dtype=float); s.h=s.l if h is None else np.asarray(h,dtype=float)
    def __add__(s,o): o=iv(o); return I(dn(s.l+o.l),up(s.h+o.h))
    __radd__=__add__
    def __neg__(s): return I(-s.h,-s.l)
    def __sub__(s,o): return s+(-iv(o))
    def __rsub__(s,o): return iv(o)+(-s)
    def __mul__(s,o):
        o=iv(o); p=[s.l*o.l,s.l*o.h,s.h*o.l,s.h*o.h]; return I(dn(np.minimum(np.minimum(p[0],p[1]),np.minimum(p[2],p[3]))),up(np.maximum(np.maximum(p[0],p[1]),np.maximum(p[2],p[3]))))
    __rmul__=__mul__
    def __truediv__(s,o):
        o=iv(o); assert np.all(o.l>0),'division by an interval that is not positive'
        return I(dn(np.minimum(s.l/o.l,s.l/o.h)),up(np.maximum(s.h/o.l,s.h/o.h)))
    def __rtruediv__(s,o): return iv(o)/s
    def pos(s): return I(np.maximum(s.l,0.),np.maximum(s.h,0.))
    def sqrt(s): assert np.all(s.l>=0); return I(np.maximum(dn(np.sqrt(s.l)),0.),up(np.sqrt(s.h)))
    def __getitem__(s,k): return I(s.l[k],s.h[k])
def iv(x):
    if isinstance(x,I): return x
    if isinstance(x,Fr): z=float(x); return I(z) if Fr(z)==x else I(dn(z),up(z))
    return I(x)                                                       # floats and integers below 2^53 are exact
PI=I(math.pi,up(math.pi))                                             # 3.141592653589793115... < pi < next double
LN2=I(0.6931471805599452,0.6931471805599454); LN3=I(1.0986122886681096,1.0986122886681100)
LOG={Fr(1,2):LN2,Fr(1):LN3,Fr(3,2):2*LN2}                             # ln(2S+1)
def asin(w,K=46):                                                     # arcsin(sqrt(w)), 0<=w<=1/2, positive series, geometric tail
    assert np.all(w.h<=0.5000001); r=I(np.zeros_like(w.l)); c=[Fr(math.comb(2*k,k),4**k*(2*k+1)) for k in range(K+1)]
    for k in range(K-1,-1,-1): r=I(dn(dn(r.l*w.l)+iv(c[k]).l),up(up(r.h*w.h)+iv(c[k]).h))
    return w.sqrt()*I(r.l,up(r.h+2.0**(-K+2)))                        # tail: sum_{k>=K} c_k w^k <= 2 w^K <= 2^(1-K) (1+1e-4)
def acos1(x):                                                         # arccos(1-x) for 0<=x<=2
    x=iv(x); small=asin(I(np.minimum(x.l/2,.5),np.minimum(x.h/2,.5)))*2; b=1-x/2; big=PI-2*asin(I(np.clip(b.l,0.,.5),np.clip(b.h,0.,.5)))
    lo=np.where(x.l<=1,small.l,big.l); hi=np.where(x.h<=1,small.h,big.h); return I(np.maximum(lo,0.),np.minimum(hi,PI.h))
def omc(t,K=15):                                                      # 1-cos t for 0<=t<=pi+: alternating series, remainder below t^(2K+2)/(2K+2)!
    u=t*t; r=I(np.zeros_like(t.l))
    for k in range(K,0,-1): r=iv(Fr(1,math.factorial(2*k)))-u*r
    e=1e-15; r=u*r; return I(np.maximum(dn(r.l-e),0.),up(r.h+e))      # (3.15)^32/32! < 1e-18
def cbrt(x):                                                          # cube root of a double, checked by multiplication
    if x==0: return I(0.)
    c=float(x)**(1/3.); r=I(c*(1-4e-15),c*(1+4e-15)); assert (I(r.l)*r.l*r.l).h<=x<=(I(r.h)*r.h*r.h).l; return r
