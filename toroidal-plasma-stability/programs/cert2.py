# RIGOROUS, second program (own interval arithmetic: numpy float64, every operation rounded outward with nextafter; no log function used).
# Usage: cert2.py exA.json | exB.json | exC.json. Same statement as cert1 but: variables (r,z,w), w=1/F0, derivatives of m and B by jets (value, d/dr, d/dz), plain interval bisection.
import numpy as np, sys, time, resource, json, os
from fractions import Fraction as Fr
np.seterr(all='ignore')
dn=lambda a:np.nextafter(a,-np.inf); up=lambda a:np.nextafter(a,np.inf)
class Iv:
    __slots__=('a','b')
    def __init__(s,a,b=None): s.a=np.asarray(a,float); s.b=s.a if b is None else np.asarray(b,float)
    def __add__(s,o): o=iv(o); return Iv(dn(s.a+o.a),up(s.b+o.b))
    __radd__=__add__
    def __neg__(s): return Iv(-s.b,-s.a)
    def __sub__(s,o): return s+(-iv(o))
    def __rsub__(s,o): return iv(o)+(-s)
    def __mul__(s,o):
        o=iv(o); p=(s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b)
        return Iv(dn(np.minimum(np.minimum(p[0],p[1]),np.minimum(p[2],p[3]))),up(np.maximum(np.maximum(p[0],p[1]),np.maximum(p[2],p[3]))))
    __rmul__=__mul__
    def inv(s):
        bad=~((s.a>0)|(s.b<0)); return Iv(np.where(bad,-np.inf,dn(1/s.b)),np.where(bad,np.inf,up(1/s.a)))
    def __truediv__(s,o): return s*iv(o).inv()
    def __rtruediv__(s,o): return iv(o)*s.inv()
    def sq(s):
        lo=np.where((s.a<=0)&(s.b>=0),0.0,np.minimum(abs(s.a),abs(s.b))); hi=np.maximum(abs(s.a),abs(s.b)); return Iv(np.maximum(dn(lo*lo),0),up(hi*hi))
    def sqrt(s): return Iv(np.where(s.a>0,np.maximum(dn(np.sqrt(s.a)),0),np.nan),up(np.sqrt(s.b)))
def iv(x): return x if isinstance(x,Iv) else (Iv(x) if float(x).is_integer() else Iv(dn(np.float64(x)),up(np.float64(x))))
def q(p,k): return Iv(np.float64(p))/Iv(np.float64(k))
def qf(f): return q(f.numerator,f.denominator)
class J:   # jet: value, d/dr, d/dz
    __slots__=('v','r','z')
    def __init__(s,v,r=0,z=0): s.v=iv(v); s.r=iv(r); s.z=iv(z)
    def __add__(s,o): o=jt(o); return J(s.v+o.v,s.r+o.r,s.z+o.z)
    __radd__=__add__
    def __neg__(s): return J(-s.v,-s.r,-s.z)
    def __sub__(s,o): return s+(-jt(o))
    def __rsub__(s,o): return jt(o)+(-s)
    def __mul__(s,o): o=jt(o); return J(s.v*o.v,s.r*o.v+s.v*o.r,s.z*o.v+s.v*o.z)
    __rmul__=__mul__
    def inv(s): w=s.v.inv(); k=-(w.sq()); return J(w,k*s.r,k*s.z)
    def __truediv__(s,o): return s*jt(o).inv()
    def sqrt(s): w=s.v.sqrt(); k=q(1,2)/w; return J(w,k*s.r,k*s.z)
def jt(x): return x if isinstance(x,J) else J(x)
NT=24
def series(w,der=False):   # S(w)=sum w^k/(2k+1), 0<=w<=W<1 ; tail of S < W^NT/(1-W), tail of S' < W^(NT-1)/(1-W); both checked < 1e-15
    W=float(np.max(w.b)); assert 0<=float(np.min(w.a)) and W<0.7 and 1.01*W**(NT-1)/(1-W)<1e-15
    t=Iv(0.0)
    if not der:
        for k in range(NT-1,-1,-1): t=t*w+q(1,2*k+1)
        return t+Iv(0.0,1e-15)
    for k in range(NT-1,0,-1): t=t*w+q(k,2*k+1)
    return t+Iv(0.0,1e-15)
def Lfun(r):     # ln r/(r-1)=2 S(y^2)/(r+1), y=(r-1)/(r+1) ; jets in r. L is decreasing: value from the end points
    def val(t): y=(t-1)/(t+1); return Iv(2.0)*series(y.sq())/(t+1)
    lo=val(Iv(r.b)); hi=val(Iv(r.a)); v=Iv(lo.a,hi.b)
    def der(t):
        y=(t-1)/(t+1); s1=(t+1).inv(); w=y.sq(); yp=Iv(2.0)*s1.sq()
        return Iv(2.0)*(series(w,True)*(Iv(2.0)*y*yp)*s1-series(w)*s1.sq())
    d1=der(Iv(r.a)); d2=der(Iv(r.b)); return v,Iv(d1.a,d2.b)       # L' increasing
def Cval(r,z,w,E):
    al,k2,d,P,A,M,ZB,mono=E['al'],E['k2'],E['d'],E['P'],E['A'],E['A']+E['P'],E['ZB'],E['m1']; c=lambda f:J(qf(f))
    u=w.sq(); Lv,Ld=Lfun(r); R=J(r,1,0); Zz=J(z,0,1); L=J(Lv,Ld,0); x=R-1
    Ux=c(k2/4)*x+c(d)*(R*L-1); U=x*Ux; W2=c(al)*R+c(1-al); psi=W2*Zz+U; a2=qf(2*A)*u
    ph=(J(1.0)-J(a2)*psi).sqrt(); pU=(J(1.0)-J(a2)*U).sqrt(); Y=c(k2/2)+c(d)*L
    m0=(c(P)+J(qf(M)*a2)*Ux/(pU+1))/(R*Y*2.0)
    m1=J(0.0); xp=[J(1.0)]; zp=[J(1.0)]
    for _ in range(4): xp.append(xp[-1]*x); zp.append(zp[-1]*Zz)
    for i,k,cf in mono: m1=m1+c(cf)*xp[i]*zp[k]
    m=m0+Zz*m1; h=c(al)*Zz+x*Y
    B=J(qf(M*A)*u)/(pU+ph)-(R/W2)*(c(al)*m0+h*m1)
    ri=r.inv(); lam=-(Iv(2.0)*m.r)-(B.v+Iv(2.0)*z*B.z)*ri+qf(A*A)*u*ri*((ph.v.sq()).inv())
    kap=w*(qf(M)-qf(A)/ph.v); PI=Iv(3.141592653589793,3.1415926535897936)
    eta=Iv(1.0)-qf(2*M*ZB)*Iv(w.b)/PI; assert (eta.a>0.3).all()
    return lam-m.v.sq()-(z*B.v.sq()+kap.sq())*ri/eta, psi.v
if __name__=="__main__":
    t0=time.time(); fn=sys.argv[1]; e=json.load(open(fn if os.path.exists(fn) else os.path.join(os.path.dirname(os.path.abspath(__file__)),fn)))
    E={k:Fr(e[k]) for k in ('al','k2','d','ZB','psib','rl','rh','F2min','c0')}; E['P']=2*(E['al']+E['k2']); E['A']=2*(1-E['al'])+4*E['d']; E['m1']=[(i,k,Fr(c)) for i,k,c in e['m1']]
    if E['rl']<Fr(2,5): NT=110
    ZB=qf(E['ZB']); C0=float(up(np.float64(E['c0']))); PB=float(up(np.float64(E['psib']))); wmax=float(up(up(np.sqrt(float(1/E['F2min']))))); assert Fr(wmax)**2>=1/E['F2min']
    g0=np.linspace(float(E['rl']),float(E['rh']),20001); assert g0[0]<1<g0[-1]
    def Uof(t): l,_=Lfun(t); return (t-1)*(qf(E['k2']/4)*(t-1)+qf(E['d'])*(t*l-1))
    ulo=np.where((g0[:-1]<=1)&(g0[1:]>=1),0.0,np.where(g0[1:]<1,Uof(Iv(g0[1:])).a,Uof(Iv(g0[:-1])).a)); ch=((qf(E['al'])*Iv(g0[:-1])+qf(1-E['al']))*ZB.sq()).a+ulo
    ends=(Uof(Iv(g0[:1])).a[0]>PB,Uof(Iv(g0[-1:])).a[0]>PB); print('example',e['name'],'U at the ends > psib:',ends,' chord bound:',(ch>PB).all(),'min %.6f'%ch.min()); assert all(ends) and (ch>PB).all()
    n=(40,12,6); g=[np.linspace(a,b,k+1) for a,b,k in zip((g0[0],0,0),(g0[-1],float(up(ZB.sq().b)),wmax),n)]
    I=np.stack(np.meshgrid(*[np.arange(k) for k in n],indexing='ij'),-1).reshape(-1,3)
    B=np.stack([np.stack([g[k][I[:,k]],g[k][I[:,k]+1]],1) for k in range(3)],1)   # (N,3,2)
    ok=out=vis=0; low=9.; depth=0; CH=5000
    stack=[B]; 
    while stack:
        X=stack.pop()
        if len(X)>CH: stack.append(X[CH:]); X=X[:CH]
        vis+=len(X); c,psi=Cval(Iv(X[:,0,0],X[:,0,1]),Iv(X[:,1,0],X[:,1,1]),Iv(X[:,2,0],X[:,2,1]),E)
        o=psi.a>PB; good=(~o)&(c.a>C0); out+=o.sum(); ok+=good.sum()
        if good.any(): low=min(low,c.a[good].min())
        X=X[~(o|good)]
        if len(X)==0: continue
        wd=(X[:,:,1]-X[:,:,0])*np.array([1.,2.5,3.]); k=wd.argmax(1); i=np.arange(len(X)); mid=(X[i,k,0]+X[i,k,1])/2
        if wd.max(1).min()<1e-6 or vis>6e7: print('STOP',X[0],c.a[~(o|good)][:1]); print('RESULT cert2 FAIL'); sys.exit(1)
        A1=X.copy(); A2=X.copy(); A1[i,k,1]=mid; A2[i,k,0]=mid; stack.append(np.concatenate([A1,A2]))
    print('boxes proved',ok,'outside',out,'visited',vis,'smallest lower bound %.5f'%low,'time %.1f'%(time.time()-t0),'rss MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//2**20)
    print('RESULT cert2 OK: example',e['name'],'C >',E['c0'],'for all F0^2 >=',E['F2min'])
