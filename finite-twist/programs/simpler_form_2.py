# simpler_form_2.py: the simpler form of Section 10.7 for ALL T in (0,1.45], written separately from simpler_form_1.py. It also computes the numbers at T=0 once more.
# LOGIC (differs from simpler_form_1.py): for fixed beta the bracket of (2.9) does not increase with T and its eps-interval grows with T. So ONE evaluation at T=1.45
# with ONE beta bounds c(T) from below for all T<=1.45, provided the sign condition of Lemma 10.2 holds with this beta for all T<=1.45. For eps>=4/9 it holds by (6.4);
# the set {(T,eps): .24<=T<=1.45, 1/2-(T/3)ln2<=eps<=4/9} is covered by adaptive rectangles.
# MEASURE: distribution function of cal E by nested one-dimensional monotone sums (N1 exact -> N2 -> N3) with steps inside the support, upper and lower.
# ARITHMETIC: intervals [lo,hi] in numpy, every operation widened outward (nextafter; 4 ulp for libm functions); sums widened by n*2^-52*sum|terms|.
import numpy as np, sys, time, resource
t0=time.time(); inf=np.inf
def dn(x,k=1):
    for _ in range(k): x=np.nextafter(x,-inf)
    return x
def up(x,k=1):
    for _ in range(k): x=np.nextafter(x,inf)
    return x
class I:
    __array_ufunc__=None
    def __init__(s,lo,hi=None): s.lo=np.asarray(lo,float); s.hi=s.lo if hi is None else np.asarray(hi,float)
    def __add__(s,o): o=iv(o); return I(dn(s.lo+o.lo),up(s.hi+o.hi))
    __radd__=__add__
    def __neg__(s): return I(-s.hi,-s.lo)
    def __sub__(s,o): return s+(-iv(o))
    def __rsub__(s,o): return iv(o)-s
    def __mul__(s,o):
        o=iv(o); p=np.broadcast_arrays(s.lo*o.lo,s.lo*o.hi,s.hi*o.lo,s.hi*o.hi); return I(dn(np.minimum.reduce(p)),up(np.maximum.reduce(p)))
    __rmul__=__mul__
    def __truediv__(s,o):
        o=iv(o); assert np.all(o.lo>0); return s*I(dn(1/o.hi),up(1/o.lo))
    def __rtruediv__(s,o): return iv(o)/s
def iv(x): return x if isinstance(x,I) else I(x)
def mono(f,x,k=4,inc=True):
    a,b=(x.lo,x.hi) if inc else (x.hi,x.lo); return I(dn(f(a),k),up(f(b),k))
sqrt=lambda x: mono(np.sqrt,I(np.maximum(x.lo,0),x.hi),1)
def clip0(x): return I(np.maximum(x.lo,0),np.maximum(x.hi,0))
def imax(x,c): return I(np.maximum(x.lo,c),np.maximum(x.hi,c))
def hull(*a): return I(np.minimum.reduce(np.broadcast_arrays(*[x.lo for x in a])),np.maximum.reduce(np.broadcast_arrays(*[x.hi for x in a])))
LN2=I(dn(np.log(2),2),up(np.log(2),2)); EST3=sqrt(I(12.))/6.; EST2=sqrt(I(6.))/4.
def F1(x): return np.arccos(np.clip(1-x/2,-1,1))/np.pi           # P(2-2cos q<=x)
AL=3e-12                                                          # relative allowance of all cdf sums (n=6000 terms)
import os
nA=int(os.environ.get('COVER_NA','6000')); KT=int(os.environ.get('COVER_KT','7000')); tt=8*(np.arange(KT+1)/KT)**2
def conv(l,Fup,Flo,top):   # bounds of int F(l-s(a)) da/pi, a in the support; F(l-s(a)) decreases in a
    am=np.arccos(max(1-l/2,-1.)) if l>1e-4 else 2*np.arcsin(np.sqrt(l)/2); a=am*np.arange(nA+1)/nA; s=4*np.sin(a/2)**2
    hi=Fup(np.minimum((l-s[:-1])*(1+1e-13)+1e-15,top)).sum()/nA*am/np.pi; lo=Flo(np.minimum(np.maximum((l-s[1:])*(1-1e-13)-1e-15,0),top)).sum()/nA*am/np.pi
    return hi*(1+AL)+1e-13,max(lo*(1-AL)-1e-13,0)
def F1u(x): return F1(np.maximum(x,0)*(1+1e-12)+1e-14)+1e-15
def F1l(x): return np.maximum(F1(np.maximum(x*(1-1e-12)-1e-14,0))-1e-15,0)
N2=np.array([(0,0)]+[conv(t,F1u,F1l,4.) for t in tt[1:-1]]+[(1,1)]); N2u,N2l=np.minimum(N2[:,0],1),N2[:,1]
def N2U(x): return N2u[np.minimum(np.ceil(KT*np.sqrt(np.maximum(x,0)/8)*(1+1e-12)).astype(int),KT)]
def N2L(x): return N2l[np.maximum(np.floor(KT*np.sqrt(np.maximum(x,0)/8)*(1-1e-12)).astype(int),0)]
g3=np.unique(np.concatenate([np.geomspace(1e-6,.1,500*nA//6000),np.linspace(.1,12,3400*nA//6000),[6.]])); g2=np.unique(np.concatenate([np.geomspace(1e-9,.1,700),np.linspace(.1,8,3000)]))
def ball(d,x): return (x**1.5/(6*np.pi**2) if d==3 else x/(4*np.pi))
def table(d,g):
    u=np.empty(len(g)); w=np.empty(len(g))
    for i,x in enumerate(g):
        if x>=4*d: u[i]=w[i]=1; continue
        if x>.02: u[i],w[i]=conv(x,N2U,N2L,8.) if d==3 else conv(x,F1u,F1l,4.)
        else: u[i],w[i]=1,0
        if x<.3: u[i]=min(u[i],ball(d,x/(1-x/8))*(1+1e-12)); w[i]=max(w[i],ball(d,x)*(1-1e-12))   # r^2>=E>=r^2-r^4/12
    return np.minimum(u,1),w
U3,L3=table(3,g3); U2,L2=table(2,g2)
print('cdf: max width d=3 %.2e d=2 %.2e; N3(6) in [%.6f,%.6f] (exact 0.5), N2(4) in [%.6f,%.6f] (exact .5)  %.0fs'%((U3-L3).max(),(U2-L2).max(),L3[g3==6][0],U3[g3==6][0],np.interp(4,g2,L2),np.interp(4,g2,U2),time.time()-t0),flush=True)
def stepsum(c,U,L):  # upper bound of int_{E>g0} f dN if f<=c[i] on (g[i],g[i+1])
    d=np.concatenate([[-c[0]],c[:-1]-c[1:],[c[-1]]]); d=up(d); t=np.where(d>0,d*U,d*L); return up(t.sum()+len(t)*2.3e-16*np.abs(t).sum())
def Deps(e,C): return imax(3.*e+(4.-6.*e)*C,.03)
def Dhull(x,y,Clo,Chi): return hull(*[Deps(I(e),I(c.lo,c.hi)) for e in (x,y) for c in (Clo,Chi)])   # linear in eps, monotone in C
def gfun(y,T): r=sqrt(y); x=r/(2.*T); return r*.5/mono(np.tanh,I(np.minimum(x.lo,300),np.minimum(x.hi,300)))
def slope(y,T):  # g'(y)=q(x)/(4 sqrt y), q=coth x - x/sinh^2 x, increasing in x
    r=sqrt(y); x=r/(2.*T); lo,hi=np.minimum(x.lo,40),np.minimum(x.hi,40)
    def q(z): z=np.maximum(z,.02); return 1/np.tanh(z)-z/np.sinh(z)**2
    # q(z)=2z/3-4z^3/45+... : for z<.02 use [2z/3(1-z^2/5), 2z/3]
    ql=np.where(lo<.02,2*lo/3*(1-lo*lo/5)*(1-1e-15),q(lo)-1e-12); qh=np.where(hi<.02,2*hi/3*(1+1e-15),q(hi)+1e-12); qh=np.where(x.hi>40,1+1e-12,qh)
    return I(dn(ql,4),up(qh,4))/(4.*r)
A3,Z3=g3[:-1],g3[1:]; CA=I(1.)-I(A3)/6.; CZ=I(1.)-I(Z3)/6.
def bracket(T,b,cells):   # lower bound for the bracket, all eps in the interval at T
    lo=(I(.5)-I(T)*LN2/3.).lo; ed=np.linspace(lo,EST3.hi,cells+1); ed[0]=lo; ed[-1]=EST3.hi; res=[]
    for x,y in zip(ed[:-1],ed[1:]):
        D=Dhull(x,y,CA,CZ).hi; w=clip0(I(1.)-I(b)*I(A3)); c=(w*gfun(2.*I(A3)*I(D),I(T))/I(A3)).hi
        k=ball(3,g3[0])*1.01/g3[0]; head=3*T*k+np.sqrt(D[0]/2)*1.5*k*np.sqrt(g3[0])      # x coth x<=1+x
        res.append((I(.5)-3.*I(b)*(I(1.)-I(x))-I(stepsum(c,U3,L3))-I(head*1.01)).lo)
    return float(min(res))
def signint(Ta,Tb,x,y,b):   # lower bound of int (1-bE)^+ g'(2 E D) C over the rectangle
    D=Dhull(x,y,CA,CZ); Y=2.*I(A3,Z3)*D; w=clip0(I(1.)-I(b)*I(A3,Z3)); f=w*slope(Y,I(Ta,Tb))*I(CZ.lo,CA.hi); return -stepsum((-f).hi,U3,L3)
if __name__=='__main__':
    B=.05
    v=bracket(1.45,B,120); print('bracket(T=1.45, beta=.05), all eps in [%.4f,%.4f]: >= %.5f  -> lower bound of c(T) for all T<=1.45 once the sign condition is covered'%(.5-1.45*np.log(2)/3,EST3.hi,v),flush=True)
    st=[(.24+1.21*i/22,.24+1.21*(i+1)/22) for i in range(22)]; st[-1]=(st[-1][0],1.45); n=0; worst=9; wh=None; todo=[]; ok=True
    for Ta,Tb in st:
        lo=(I(.5)-I(Tb)*LN2/3.).lo; m=max(1,int(np.ceil((4/9-lo)/.03))); e=np.linspace(lo,up(4/9),m+1); e[0]=lo; todo+=[(Ta,Tb,x,y) for x,y in zip(e[:-1],e[1:])]
    while todo:
        Ta,Tb,x,y=todo.pop(); s=signint(Ta,Tb,x,y,B); n+=1
        if s>0:
            if s<worst: worst=s; wh=(Ta,Tb,x,y)
        else:
            if n>6000 or Tb-Ta<1e-4: print('NOT COVERED',Ta,Tb,x,y,s); ok=False; break
            if (Tb-Ta)>2*(y-x): M=(Ta+Tb)/2; todo+=[(Ta,M,x,y),(M,Tb,x,y)]
            else: M=(x+y)/2; todo+=[(Ta,Tb,x,M),(Ta,Tb,M,y)]
    print('sign condition of Lemma 10.2, beta=.05: covered=%s, %d rectangles, smallest lower bound %.5f at'%(ok,n,worst),['%.4f'%z for z in wh],'%.0fs'%(time.time()-t0),flush=True)
    print('below T=.24: eps>=1/2-(.24/3)ln2 = %.6f > 4/9 = %.6f -> (6.4)'%((I(.5)-I(.24)*LN2/3.).lo,4/9))
    pr={.1:.135,.2:.126,.3:.118,.5:.109,.7:.098,1.:.069,1.2:.041,1.3:.024,1.4:.015,1.45:.006}
    for T in pr:
        v,b=max((bracket(T,b,60),b) for b in ((.12,) if T<.25 else (.1,.08) if T<.4 else (.05,.06,.07))); lo=.5-T*np.log(2)/3; s=9
        if T>.24:
            e=np.linspace(lo-1e-15,up(4/9),13); s=min(signint(T,T,x,y,b) for x,y in zip(e[:-1],e[1:]))
        print('T=%.2f beta=%g c>=%.5f printed %.3f %s   sign %s'%(T,b,v,pr[T],'OK' if v>=pr[T] else 'LOWER THAN PRINTED','(6.4)' if s==9 else '>=%.4f'%s),flush=True)
    print('CONTROLS that must fail: bracket(T=1.60,beta=.05)>=%.4f, bracket(T=1.70,beta=.03)>=%.4f, sign at T=1.45, beta=0: %.4f'%(bracket(1.6,.05,60),bracket(1.7,.03,60),signint(1.45,1.45,.165,.1651,0.)))
    def m0(d,cc,hopf,lo,hi,bs,cells=40):
        g,U,L=(g3,U3,L3) if d==3 else (g2,U2,L2); A=g[:-1]; ed=np.linspace(lo,hi,cells+1); ed[-1]=hi; best=-9
        for b in bs:
            r=[]
            for x,y in zip(ed[:-1],ed[1:]):
                c1=max(cc(x)[0],cc(y)[0])*(1+1e-15); c2=max(cc(x)[1],cc(y)[1])*(1+1e-15); assert c2<=c1*(1+1e-14) or 2*b*d*(c1+c2)>=c2
                D=clip0(float(d)*(I(c1)+I(c2)*(I(1.)-I(A)/(2.*d)))); f=(clip0(I(1.)-I(b)*I(A))*sqrt(D/(2.*I(A)))).hi
                head=np.sqrt(d*(c1+c2)/2)*(1.5 if d==3 else 2)*ball(d,g[0])/np.sqrt(g[0])*1.02; r.append(float((I(.5)-I(b)*float(d)*(I(1.)-I(min(hopf(x),hopf(y))))-I(stepsum(f,U,L))).lo-head-1e-12))
            best=max(best,min(r))
        return best
    e3,e2=float(EST3.hi),float(EST2.hi)
    print('m_3 (c_2=min(e,4/3-2e)) >= %.5f ; with the version-1 value c_2=e: %.5f ; m_2>=%.5f'%(m0(3,lambda e:(e,min(e,4/3-2*e)),lambda e:e,.5,e3,(.11,.12,.13)),m0(3,lambda e:(e,e),lambda e:e,.5,e3,(.11,.12,.13)),m0(2,lambda e:(e,min(e,1.5-2*e)),lambda e:e,.5,e2,(.16,.17,.18),60)))
    for d,ls,p in ((3,(.1,.4,.8,1.2),(.125,.096,.058,.021)),(2,(.02,.1),(.029,.015))):
        for la,q in zip(ls,p):
            v=m0(d,lambda e:(e+la/(2*d),e+la/d),lambda e:e-la/(2*d),.5,e3 if d==3 else e2,(.12,.14,.17,.2) if d==3 else (.18,.2,.23)); print('staggered d=%d lam=%g >= %.5f printed %.3f %s'%(d,la,v,q,'OK' if v>=q else 'LOWER'))
    for d,ls,p in ((3,(.1,.5,.8,1.,1.5,1.9),(.128,.104,.088,.078,.057,.042)),(2,(.1,.3),(.024,.008))):
        for a,q in zip(ls,p):
            v=m0(d,lambda e:(e*(4+2*a)/(4+a),e*(4+2*a+a*a/2)/(4+a)),lambda e:4*e/(4+a),.5,(d+1)/(2*d),(.12,.135,.15) if d==3 else (.18,.21)); print('easy plane d=%d del=%g >= %.5f printed %.3f %s'%(d,a,v,q,'OK' if v>=q else 'LOWER'))
    for d,p in ((2,(.541,.402,.288,.192,.109)),(3,(.750,.624,.522,.437,.365))):
        g,U,L=(g3,U3,L3) if d==3 else (g2,U2,L2); A=g[:-1]; o=[]
        for a,q in zip((0,.5,1,1.5,2),p):
            c1=1+a/2; c2=c1+a*a/8; f=(clip0(I(1.)-I(A)/(2.*d))*sqrt(clip0(float(d)*(I(c1)+I(c2)*(I(1.)-I(A)/(2.*d))))/(2.*I(A)))).hi; J=stepsum(f,U,L)+np.sqrt(d*(c1+c2)/2)*2*ball(d,g[0])/np.sqrt(g[0])*1.02; h=8/(4+a); v=h/2-np.sqrt(h)*J-1e-12; o.append('%.4f/%.3f%s'%(v,q,'' if v>=q else ' LOWER'))
        print('S=1 d=%d computed/printed:'%d,' '.join(o))
    print('RESULT simpler_form_2 done %.0fs maxrss %.0f MB'%(time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
