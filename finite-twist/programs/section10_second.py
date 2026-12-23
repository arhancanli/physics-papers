# section10_second.py: second and separate program for the constants of Sections 12.1 and 12.2 (Section 10 in version 1, hence the name; and once more for Proposition 2.1). Written without the other programs of this folder.
# Part A: interval arithmetic. Every operation on doubles is rounded outwards (nextafter); the node values of 4 sin^2(q/2) are Arb balls. Graded mesh; on each cell the
#         better of (i) monotonicity in E and (ii) midpoint value +- h^2/24 times the range of the second derivatives. Bounds from both sides.
# Part B: the two energies of Proposition 12.2 with exact fractions: Rayleigh quotient of a product of 4x4 clusters, and max (Bv)_i/v_i for the weighted 4x4 cluster.
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla, itertools, math, sys, resource
from fractions import Fraction as Fr
from flint import arb, ctx
ctx.prec=120
up=lambda x:np.nextafter(x,np.inf); dn=lambda x:np.nextafter(x,-np.inf)
class I:
    def __init__(s,lo,hi=None): s.lo=np.asarray(lo,float); s.hi=s.lo if hi is None else np.asarray(hi,float)
    def __add__(s,o): o=w(o); return I(dn(s.lo+o.lo),up(s.hi+o.hi))
    __radd__=__add__
    def __neg__(s): return I(-s.hi,-s.lo)
    def __sub__(s,o): return s+(-w(o))
    def __rsub__(s,o): return w(o)+(-s)
    def __mul__(s,o):
        o=w(o); p=[s.lo*o.lo,s.lo*o.hi,s.hi*o.lo,s.hi*o.hi]; return I(dn(np.minimum(np.minimum(p[0],p[1]),np.minimum(p[2],p[3]))),up(np.maximum(np.maximum(p[0],p[1]),np.maximum(p[2],p[3]))))
    __rmul__=__mul__
    def inv(s): assert np.all(s.lo>0); return I(dn(1/s.hi),up(1/s.lo))
    def __truediv__(s,o): return s*w(o).inv()
    def __rtruediv__(s,o): return w(o)*s.inv()
    def sqrt(s): assert np.all(s.lo>=0); return I(np.maximum(dn(np.sqrt(s.lo)),0),up(np.sqrt(s.hi)))
    def exp(s): return I(np.exp(s.lo)*(1-1e-14),np.exp(s.hi)*(1+1e-14))
    def __getitem__(s,k): return I(s.lo[k],s.hi[k])
def w(x): return x if isinstance(x,I) else (dec(x) if isinstance(x,str) else I(x))
def ball(b): m=float(b.mid()); r=float(b.rad()); return m-r-4e-16*abs(m)-1e-300, m+r+4e-16*abs(m)+1e-300
def dec(s): lo,hi=ball(arb(s)); return I(lo,hi)
class Kink:  # f=(1-bE)^+ (P/E-Q)^(1/2), decreasing in E as long as P/E>Q on the support
    def __init__(s,b,P,Q): s.b,s.P,s.Q=w(b),w(P),w(Q); s.amp=float(s.P.sqrt().hi)
    def val(s,E):
        g=s.P/E-s.Q; f=(1-s.b*E); r=I(np.maximum(g.lo,0),np.maximum(g.hi,0)).sqrt(); return I(np.maximum(f.lo,0),np.maximum(f.hi,0))*r
    def smooth(s,E): return (s.b*E).hi<0.999
    def d12(s,E):
        r=(s.P/E-s.Q); r=I(np.maximum(r.lo,1e-3),np.maximum(r.hi,1e-3)).sqrt(); f=1-s.b*E; g1=-(s.P/(E*E)); g2=2*s.P/(E*E*E); r1=g1/(2*r); r2=g2/(2*r)-(g1*g1)/(4*r*r*r)
        return f*r1-s.b*r, f*r2-2*s.b*r1
class G2:   # exp(-c E)/sqrt E
    def __init__(s,c): s.c=w(c); s.amp=1.
    def val(s,E): return (-(s.c*E)).exp()/E.sqrt()
    def smooth(s,E): return E.lo>0
    def d12(s,E): f=s.val(E); a=s.c+1/(2*E); return -(f*a), f*(a*a+1/(2*E*E))
class G3:   # (2-E/6)/sqrt E
    amp=2.
    def val(s,E): return 2/E.sqrt()-E.sqrt()/6
    def smooth(s,E): return E.lo>0
    def d12(s,E): q=E.sqrt(); return -(1/(E*q))-1/(12*q), 1.5/(E*E*q)+1/(24*E*q)
def nodes(n,p=2):
    q=[math.pi*(i/n)**p for i in range(n+1)]; q[-1]=3.14159265358979; s=[]; m=[]
    for a in q: s.append(ball(4*(arb(a)/2).sin()**2))
    s[-1]=(s[-1][0],4.); s[0]=(0.,0.)
    for a,b in zip(q,q[1:]): m.append(ball(4*(arb(0.5*(a+b))/2).sin()**2))
    q=np.array(q); s=np.array(s); m=np.array(m); return q,I(s[:,0],s[:,1]),I(m[:,0],m[:,1])
# note: the midpoint in floating point differs from the true midpoint by < 1e-15; this and the strip [3.14159265358979,pi] are covered by the 1e-9 added in total()
def integral(fs,d,n):
    """two-sided bounds for (1/pi^d) int_[0,pi]^d f(E(q)) dq for all f in fs"""
    q,s,m=nodes(n); h=np.diff(q); lo=np.zeros(len(fs)); hi=np.zeros(len(fs)); sa=I(s.lo[:-1],s.lo[:-1]*0+s.hi[:-1]); sb=s[slice(1,None)]
    rng=I(s.lo[:-1],s.hi[1:]); sq=rng*(4-rng); sq=I(np.maximum(sq.lo,0),np.minimum(sq.hi,4.)); co=2-rng
    outer=range(n) if d==2 else [(i,j) for i in range(n) for j in range(i,n)]
    for o in outer:
        ix=(o,) if d==2 else o; mult=1 if d==2 else (1 if o[0]==o[1] else 2)
        A=sa; Bh=sb; M=m; vol=h.copy()
        for i in ix: A=A+sa[i]; Bh=Bh+sb[i]; M=M+m[i]; vol=vol*h[i]
        first=all(i==0 for i in ix); k0=1 if first else 0; sl=slice(k0,None); A=A[sl]; Bh=Bh[sl]; M=M[sl]; V=vol[sl]; R=I(A.lo,Bh.hi)
        for a,f in enumerate(fs):
            U=f.val(I(A.lo)).hi; Lw=f.val(I(Bh.hi)).lo; ok=f.smooth(R)
            if ok.any():
                f1,f2=f.d12(I(R.lo[ok],R.hi[ok])); mid=f.val(I(M.lo[ok],M.hi[ok])); corr=I(np.zeros(ok.sum()))
                for i in ix: corr=corr+(h[i]**2/24)*(f2*sq[i]+f1*co[i])
                corr=corr+I(h[sl][ok]**2/24)*(f2*I(sq.lo[sl][ok],sq.hi[sl][ok])+f1*I(co.lo[sl][ok],co.hi[sl][ok]))
                S=mid+corr; U=U.copy(); Lw=Lw.copy(); U[ok]=np.minimum(U[ok],S.hi); Lw[ok]=np.maximum(Lw[ok],S.lo)
            hi[a]+=mult*(U*V).sum(); lo[a]+=mult*(np.maximum(Lw,0)*V).sum()
            if first:   # cell at the origin: f<=amp/sqrt E, E>=4|q|^2/pi^2, integral over the ball sector that contains the cube
                b=h[0]; hi[a]+=f.amp*(math.pi/2)*((math.pi/2)*math.sqrt(2)*b if d==2 else (math.pi/2)*1.5*b*b)
    return [(l/math.pi**d-1e-9,u/math.pi**d+1e-9) for l,u in zip(lo,hi)]
def energies():
    """exact fractions (e, eH): e_0 >= e for L a multiple of 4, e_H <= eH"""
    n=16; at=lambda i,j:4*i+j; ids=np.arange(1<<n); outer=[(at(i,3),at(i,0)) for i in range(4)]+[(at(3,j),at(0,j)) for j in range(4)]
    inner=[(at(i,j),at(i,j+1)) for i in range(4) for j in range(3)]+[(at(i,j),at(i+1,j)) for i in range(3) for j in range(4)]
    pairs=[(r,r^(1<<x)^(1<<y)) for x,y in inner for r in (np.nonzero(((ids>>x)^(ids>>y))&1)[0],)]
    def hop(v):
        o=np.zeros_like(v)
        for a,b in pairs: o[a]+=v[b]
        return o
    mf=np.full(n,.4); v=None
    for _ in range(10):
        f=np.zeros(n)
        for x,y in outer: f[x]+=mf[y]; f[y]+=mf[x]
        def mv(p): p=p.ravel(); return -hop(p)-sum(f[x]*p[ids^(1<<x)] for x in range(n) if f[x])
        v=sla.eigsh(sla.LinearOperator((1<<n,)*2,matvec=mv,dtype=float),k=1,which='SA',v0=v,tol=1e-7)[1][:,0]; mf=np.array([.5*v@v[ids^(1<<x)] for x in range(n)])
    z=np.rint(v*2**22).astype(np.int64); dot=lambda a,b:int(np.dot(a,b))      # sums of squares about 2^44, far below 2^63
    nn=dot(z,z); m=[Fr(dot(z,z[ids^(1<<x)]),2*nn) for x in range(n)]; e=(Fr(dot(z,hop(z)),nn)+sum(2*m[x]*m[y] for x,y in outer))/32
    half=np.array(sorted(sum(1<<k for k in c) for c in itertools.combinations(range(n),8))); corner={0,3,12,15}; middle={5,6,9,10}
    wt=lambda x,y: 55 if {x,y}&corner else (1000 if {x,y}<=middle else (517 if {x,y}&middle else 85))
    B=sp.csr_matrix((len(half),)*2,dtype=np.int64); diag=np.zeros(len(half),np.int64)
    for x,y in inner:   # B = -4 sum w S.S after the rotation of one sublattice: off-diagonal elements 2w or 0
        d=((half>>x)^(half>>y))&1; r=np.nonzero(d)[0]; c=np.searchsorted(half,half[r]^(1<<x)^(1<<y)); B=B+sp.csr_matrix((np.full(len(r),2*wt(x,y),dtype=np.int64),(r,c)),shape=B.shape); diag+=np.where(d==1,wt(x,y),-wt(x,y))
    B=(B+sp.csr_matrix((diag,(np.arange(len(half)),)*2),shape=B.shape)).tocsr(); assert B.dtype==np.int64 and abs(B-B.T).max()==0
    p=np.abs(sla.eigsh(B.astype(float),k=1,which='LA',tol=1e-13)[1][:,0])
    for _ in range(500): p=B@p+20000.*p; p/=p.max()
    p=np.maximum(np.rint(p*2**38),1).astype(np.int64); Bp=B@p; i=int(np.argmax(Bp/p)); top=Fr(int(Bp[i]),int(p[i]))+Fr(1,10**6)
    assert all(int(a)*top.denominator<=top.numerator*int(b) for a,b in zip(Bp,p)); W=sum(wt(x,y) for x,y in inner); assert 2*sum(wt(x,y) for x,y in inner if y==x+1)==W
    return e,top/(2*W)
if __name__=='__main__':
    r2=2**.5; good=[]
    (J2,A2)=integral([Kink(.25,2,.25),Kink('0.17',2,.25)],2,500)
    (J3,A3,g2,g3)=integral([Kink(dec('1')/6,3,.25),Kink('0.13',3,.25),G2('0.16'),G3()],3,90)
    print('J_2 in [%.6f,%.6f] J_3 in [%.6f,%.6f]'%(J2+J3)); s2=(1-r2*J2[1],1-r2*J2[0]); s3=(1-r2*J3[1],1-r2*J3[0]); good+=[s2[0]>=.54,s3[0]>=.75]
    print('spin 1: m_{2,1} in [%.6f,%.6f] m_{3,1} in [%.6f,%.6f]'%(s2+s3))
    m2=.5-.17-A2[1]/r2; m3=.5-.195-A3[1]/r2; e3=12**.5/6; m3p=.5-.24*(1-e3)-(1.5*e3*g2[1]*g3[1])**.5; der=.24-.5*(1.5*g2[0]*g3[0]/e3)**.5
    print("m_2 >= %.6f m_3 >= %.6f m_3' >= %.6f (derivative in e at e*: %.4f < 0)"%(m2,m3,m3p,der)); good+=[m2>=.036,m3>=.136,m3p>=.088,der<0]
    e,eH=energies(); print('product of 4x4 clusters: e_0 >= %.8f; weighted clusters: e_H <= %.8f'%(e-Fr(1,10**9),eH+Fr(1,10**9))); good+=[e>=Fr(5342,10000),eH<=Fr(7128,10000)]
    # Proposition 12.2 with the printed decimals 0.5342 and 0.7128, beta=0.2, c(e)=2(e_H-e); the integral I(e) is concave in e, so chords of neighbouring intervals bound it from above
    eH=.7128; es=np.linspace(.5342,6**.5/4+1e-12,41); q=integral([Kink('0.2',I(dn(2*eH-x),up(2*eH-x)),I(dn((eH-x)/2),up((eH-x)/2))) for x in es],2,240); val=[]
    for i in range(40):
        c=([q[i][1]+max(0,q[i][1]-q[i-1][0])] if i else [])+([q[i+1][1]+max(0,q[i+1][1]-q[i+2][0])] if i<39 else []); val.append(.5-.4*(1-es[i])-min(c))
    print('Proposition 12.2: order constant >= %.6f (worst interval %d of 40)'%(min(val)-1e-9,int(np.argmin(val))+1)); good.append(min(val)-1e-9>=.0565)
    # s=(1-beta E)^+ [E(P-QE)]^(-1/2), P=2e_H-e, Q=(e_H-e)/2, decreases on [0,1/beta]: P/(2Q)=1+e_H/(e_H-e)>=4.99, and (1-beta E)' dominates on [4.99,5]
    E=np.linspace(1e-3,5-1e-6,20001); good.append(all((np.diff((1-.2*E)/np.sqrt(E*(2*eH-x-(eH-x)/2*E)))<0).all() for x in es)); print('s decreasing for all 41 values of e (grid test):',bool(good[-1]))
    print('RESULT section10_second',all(map(bool,good)),'rss MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//(2**20 if sys.platform=='darwin' else 2**10)); sys.exit(0 if all(good) else 1)
