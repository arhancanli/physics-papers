# Interval arithmetic (outward rounding, 4 ulp for libm) for the criterion B_*(T) > 0 on all of (0, T0], M = 6, 8, and the slope a_*.
import math, sys
nx=math.nextafter; inf=math.inf
def dn(x,k=1):
    for _ in range(k): x=nx(x,-inf)
    return x
def up(x,k=1):
    for _ in range(k): x=nx(x,inf)
    return x
class I:
    def __init__(s,a,b=None): s.a=a; s.b=a if b is None else b
    def __add__(s,o): o=o if isinstance(o,I) else I(o); return I(dn(s.a+o.a),up(s.b+o.b))
    __radd__=__add__
    def __neg__(s): return I(-s.b,-s.a)
    def __sub__(s,o): return s+(-(o if isinstance(o,I) else I(o)))
    def __rsub__(s,o): return I(o)+(-s)
    def __mul__(s,o):
        o=o if isinstance(o,I) else I(o); p=[s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b]; return I(dn(min(p)),up(max(p)))
    __rmul__=__mul__
    def __truediv__(s,o):
        o=o if isinstance(o,I) else I(o); assert o.a>0 or o.b<0; p=[s.a/o.a,s.a/o.b,s.b/o.a,s.b/o.b]; return I(dn(min(p)),up(max(p)))
    def __rtruediv__(s,o): return I(o)/s
def F(f,x): return I(dn(f(x.a),4),up(f(x.b),4))      # f increasing
Exp=lambda x:F(math.exp,x); Log=lambda x:F(math.log,x); Tanh=lambda x:F(math.tanh,x)
W3=I(.2527310,.2527311); KAP={6:I(9.9742,9.9743),8:I(17.2636,17.2637)}   # Watson's integral; upper ends certified in criterion.py
J={6:60,8:100}
def e_low(M,T2):     # lower bound of e for every T <= T2 (the bound decreases with T)
    T=I(T2); eta=Log(1+I(float(2**(2*M+8)-1))*Exp(-(I(float(J[M]))/T)))
    return I(M*M/8.)-T/24.*((2*M+5)*Log(I(2.))+eta)
def phi0_low(qhi):   # phi_0 decreasing: value at some s with s tanh s >= qhi
    s=qhi.b+1.; lo=0.
    for _ in range(70):
        m=(lo+s)/2
        if (I(m)*Tanh(I(m))).a>=qhi.b: s=m
        else: lo=m
    return Tanh(I(s))/I(s)
def psi_low(u): return 2*(Exp(-u)-1+u)/(u*u)
def cost(M,Tb): a=I(Tb)/2.; return W3*(2*a*a+a*KAP[M])
def B(M,T1,T2):
    e=e_low(M,T2); assert e.a>0; best=None
    c=[]
    if T1>0: g=e*phi0_low(I(3.)/I(T1)); c.append(((g*g-cost(M,T2)).a,T2,1.0))
    k0=max(int(math.ceil(T2*16)),8)
    for k in range(k0,129):
        Tb=k/16.; g=e*psi_low(I(6.)/I(Tb)); c.append(((g*g-cost(M,Tb)).a,Tb,min(1.,math.floor(Tb/T2)*T1/Tb) if T1>0 else .5))
    b=max(c); s=max(dn((4*I(x[0])*I(dn(x[2]*(1-1e-15)))/(I(x[1])+KAP[M])).a) for x in c if x[0]>0) if b[0]>0 else -1
    return b[0],b[1],s
bad=0
for M,T0 in ((6,2.5),(8,5.)):
    n=int(round((T0-.05)*200)); g=[.05+ (T0-.05)*i/n for i in range(n+1)]; g[-1]=T0
    v=[B(M,x,y) for x,y in zip(g[:-1],g[1:])]; z=B(M,0,.05); ok=min(x[0] for x in v)>0 and z[0]>0; bad+=not ok
    print(('PASS ' if ok else 'FAIL ')+'M=%d J>=%dt: %d intervals on [.05t,%.1ft]: min B_* >= %.4f, min a_* >= %.4f t; (0,.05t]: B_* >= %.3f with T_b = %.2f t, a_* >= %.3f t'%(M,J[M],n,T0,min(x[0] for x in v),min(x[2] for x in v),z[0],z[1],z[2]))
    for T in (.1,.25,.5,1.,1.5,2.,2.5,3.,4.,5.):
        if T<=T0: r=B(M,T,T); print('   T=%.2f t  B_* >= %.3f  T_b=%.2f  a_* >= %.4f t'%(T,r[0],r[1],r[2]))
    for T in (T0*1.25,):
        try: r=B(M,T,T)[0]
        except AssertionError: r=-9
        print(('PASS ' if r<0 else 'FAIL ')+'control, must fail: T=%.2f t (beyond T0): %.3f < 0'%(T,r)); bad+=r>=0
W3=I(.95,.96)   # planar sum for L = 512 in the place of Watson's integral
r=B(8,1.,1.)[0]; print(('PASS ' if r<0 else 'FAIL ')+'control, must fail: d=2, L=512, M=8, T=t: %.2f < 0'%r); bad+=r>=0
print('RESULT: '+('all passed' if not bad else 'FAILED'))
