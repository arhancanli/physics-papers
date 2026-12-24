# Program one for Theorem 2.2 (T <= 1.58): inequality (12.6), p(x) + u^2 q(x) >= (1-6b(1-x)) (u/2) coth(u/2T) for u >= 0, -1 <= x <= 1, with p, q > 0, and the number v_* of (12.7).  usage: python3 one_polynomials.py [control]
# Own intervals in numpy (every operation widened) on a mesh of cells in (x,u), u <= 60; behind that u^2 q alone is enough. The means are exact: walk numbers and Watson's constant. control: p replaced by 0.99 p, and T by 1.62; both must be refused.
import numpy as np
E=1e-15
class I:
    __slots__=('l','h'); __array_priority__=1000
    def __init__(s,l,h=None): s.l=np.asarray(l,float); s.h=s.l if h is None else np.asarray(h,float)
    @staticmethod
    def of(o): return o if isinstance(o,I) else I(o)
    @staticmethod
    def w(l,h): return I(l-abs(l)*E-1e-300,h+abs(h)*E+1e-300)
    def __add__(s,o): o=I.of(o); return I.w(s.l+o.l,s.h+o.h)
    __radd__=__add__
    def __neg__(s): return I(-s.h,-s.l)
    def __sub__(s,o): return s+(-I.of(o))
    def __rsub__(s,o): return I.of(o)+(-s)
    def __mul__(s,o): o=I.of(o); a=np.array(np.broadcast_arrays(s.l*o.l,s.l*o.h,s.h*o.l,s.h*o.h)); return I.w(a.min(0),a.max(0))
    __rmul__=__mul__
    def inv(s): assert (s.l>0).all() or (s.h<0).all(); return I.w(1/s.h,1/s.l)
    def __truediv__(s,o): return s*I.of(o).inv()
    def __rtruediv__(s,o): return I.of(o)*s.inv()
    def sqrt(s): return I.w(np.sqrt(np.maximum(s.l,0)),np.sqrt(s.h))
    def sq(s): a=np.maximum(abs(s.l),abs(s.h)); b=np.where((s.l<=0)&(s.h>=0),0,np.minimum(abs(s.l),abs(s.h))); return I.w(b*b,a*a)
    def pw(s,n): return s.sq() if n==2 else (s.sq().pw(n//2) if n>2 else I(np.ones_like(s.l)))
import sys,os,json,resource
from fractions import Fraction as Fr
from math import comb
import mpmath
from mpmath import iv
D=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'polynomials.json'))); CONTROL='control' in sys.argv[1:]; P0=[Fr(z) for z in D['p']]; qc=[Fr(z) for z in D['q']]; be=Fr(D['b']); dp,dq=len(P0)-1,2*len(qc)-2
MOM=[Fr(comb(2*n,n)*sum(comb(n,j)**2*comb(2*j,j) for j in range(n+1)),36**n) for n in range(20)]; momF=lambda i:MOM[i//2] if i%2==0 else Fr(0); assert sum(z*MOM[i] for i,z in enumerate(qc))==be/2
iv.dps=30; mpmath.mp.dps=40; g=[mpmath.gamma(mpmath.mpf(k)/24) for k in (1,5,7,11)]; W0=mpmath.sqrt(6)/(32*mpmath.pi**3)*g[0]*g[1]*g[2]*g[3]; W0=iv.mpf([W0*(1-mpmath.mpf(10)**-30),W0*(1+mpmath.mpf(10)**-30)])
def vstar(pc): rat=sum((z*sum((momF(k) for k in range(i)),Fr(0)) for i,z in enumerate(pc)),Fr(0)); f=lambda z:iv.mpf(z.numerator)/z.denominator; return iv.mpf(1)/2-3*f(be)-(W0*f(sum(pc))-f(rat))/6
def check(pc,T):
    def poly(cf,X): 
        s=I(np.zeros_like(X.l)); 
        for z in cf[::-1]: f=float(z); s=s*X+I(np.nextafter(f,-9),np.nextafter(f,9))
        return s
    def mv(cf,l,h):    # mean value form on [l,h]
        m=(l+h)/2; d=[z*i for i,z in enumerate(cf)][1:]; r=(h-l)/2*(1+1e-12)+1e-16; return poly(cf,I(m))+poly(d,I(l,h))*I(-r,r)
    qq=[qc[i//2] if i%2==0 else Fr(0) for i in range(dq+1)]; nx=5000; ex=np.cos(np.linspace(np.pi,0,nx+1)); ex[0],ex[-1]=-1,1; L_,H_=ex[:-1],ex[1:]; m_=(L_+H_)/2; r_=(H_-L_)/2*(1+1e-12)+1e-16
    der=lambda cf:[z*i for i,z in enumerate(cf)][1:]
    pm,qm=poly(pc,I(m_)),poly(qq,I(m_)); dP,dQ=poly(der(pc),I(L_,H_)),poly(der(qq),I(L_,H_)); pl=mv(pc,L_,H_).l; ql=mv(qq,L_,H_).l; bf=float(be); gm_=1-6*bf*(1-m_); mn=9
    we=[0.]
    while we[-1]<60: we.append(we[-1]+4e-4*(1+.2*we[-1]))
    for a_,b_ in zip(we[:-1],we[1:]):
        kh=(b_/np.tanh(b_/2/T)/2 if b_>1e-9 else T)*(1+1e-13); u=a_*a_*(1-1e-15)            # w coth(w/2T) increasing in w
        f0=pm.l+u*qm.l-kh*gm_-1e-13; dm=np.maximum(abs(dP.l+u*dQ.l-kh*6*bf),abs(dP.h+u*dQ.h-kh*6*bf))+1e-12; v_=f0-r_*dm; v_=np.where(gm_+6*bf*r_<0,pl,v_); mn=min(mn,v_.min())
    gh=np.maximum(gm_+6*bf*r_,0)+1e-15
    tail=(60*ql-gh*(1+1e-20)/2*(1+1e-9)).min(); ok1=mn>0 and pl.min()>0 and ql.min()>0 and tail>0
    return bool(ok1),float(mn)
bad=0
for nm,P_,T_ in ((("0.99 p, T = 1.58",[z*Fr(99,100) for z in P0],1.58),("p, T = 1.62",P0,1.62)) if CONTROL else (("p, T = 1.58",P0,1.58),)):
    ok,mn=check(P_,T_); bad+=not ok; print(("CERTIFIED " if ok else "REFUSED   ")+"(12.6) for %s; smallest lower bound on the cells %.2e"%(nm,mn),flush=True)
if not CONTROL: v=vstar(P0); ok=mpmath.mpf(v.a)>=mpmath.mpf('0.001563'); bad+=not ok; print(("CERTIFIED " if ok else "REFUSED   ")+"v_* >= 0.001563; v_* =",v)
print("RESULT one_polynomials: %d refused, memory %.0f MB"%(bad,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)))
sys.exit(1 if bad else 0)
