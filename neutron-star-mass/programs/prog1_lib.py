# Program 1 (library): ball arithmetic (python-flint/arb), independent variable = log-enthalpy h, state u=r^2, w=m/r^3.
# rho0 is the ENERGY density (in units of 2.7e14 g/cm^3) at which the causal core starts.
# Taylor models on every step (polynomial + r*s^N, s in [0,1]), jets in theta=h_c up to order 2.
import sys,time
from flint import arb,arb_poly,arb_series,ctx
ctx.prec=128
PI=arb.pi(); I01=arb(0).union(arb(1))
def lo(x): return x.lower()
def hi(x): return x.upper()
def inside(a,b): return bool(a.lower()>=b.lower() and a.upper()<=b.upper())
class C: N=18
class TM:
    __slots__=('c','r')
    def __init__(s,c,r=None): s.c=c; s.r=arb(0) if r is None else r
    def co(s): 
        l=s.c.coeffs(); return l+[arb(0)]*(C.N-len(l))
    def rp(s):
        l=s.c.coeffs()
        if not l: return arb(0)
        return l[0]+sum((x.union(arb(0)) for x in l[1:]),arb(0))
    def rng(s): return s.rp()+s.r.union(arb(0))
    def __add__(s,o): return TM(s.c+o.c,s.r+o.r)
    def __sub__(s,o): return TM(s.c-o.c,s.r-o.r)
    def sc(s,k): return TM(s.c*arb_poly([k]),s.r*k)
    def __mul__(s,o):
        l=(s.c*o.c).coeffs(); h=l[C.N:]; r=arb(0)
        if h: r=h[0]+sum((x.union(arb(0)) for x in h[1:]),arb(0))
        return TM(arb_poly(l[:C.N]),r+s.r*o.rng()+o.r*s.rp())
    def inv(s):
        ctx.cap=C.N; g=TM(arb_poly((arb_series([1])/arb_series(s.co())).coeffs()))
        return TM(g.c,-(s*g).r/s.rng())
    def sqrt(s):
        ctx.cap=C.N; g=TM(arb_poly(arb_series(s.co()).sqrt().coeffs())); q=s.rng()
        assert q>0
        return TM(g.c,(s.r-(g*g).r)/(q.sqrt()+g.rp()))
    def avg(s,a=1): return TM(arb_poly([x/(k+arb(a)) for k,x in enumerate(s.co())]),s.r/(C.N+arb(a)))
    def xs(s):
        l=s.co(); return TM(arb_poly([arb(0)]+l[:C.N-1]),l[C.N-1]+s.r.union(arb(0)))
def cst(x): return TM(arb_poly([x]))
class J: # value and first derivatives in any number of directions
    __slots__=('a',)
    def __init__(s,a): s.a=a
    def __add__(s,o): return J([x+y for x,y in zip(s.a,o.a)])
    def __sub__(s,o): return J([x-y for x,y in zip(s.a,o.a)])
    def sc(s,k): return J([x.sc(k) for x in s.a])
    def __mul__(s,o): a,b=s.a,o.a; return J([a[0]*b[0]]+[a[0]*b[i]+a[i]*b[0] for i in range(1,len(a))])
    def inv(s):
        g=s.a[0].inv()
        if len(s.a)==1: return J([g])
        q=(g*g).sc(arb(-1)); return J([g]+[x*q for x in s.a[1:]])
    def sqrt(s):
        h=s.a[0].sqrt()
        if len(s.a)==1: return J([h])
        q=h.inv().sc(arb(0.5)); return J([h]+[x*q for x in s.a[1:]])
    def avg(s,a=1): return J([x.avg(a) for x in s.a])
    def xs(s): return J([x.xs() for x in s.a])
class EOS: # pieces from the centre outwards; units eps_n (or rho0) =1, G=c=1
    def __init__(s,f=None,core=('34.384','3.005','2.988'),slope=1): # above p0: eps=e0+slope*(p-p0)
        s.sl=arb(slope)
        if f is None: # p0=0, core matter only
            s.hs=[]; s.h0=arb(0); s.p0=arb(0); s.e0=arb(1); s.G=[]; s.K=[]; s.a=[]; return
        en=arb('2.7e14'); c2=arb('2.99792458e10')**2; e1=arb(1)
        rd=[arb('2.44034e7')/en,arb('3.78358e11')/en,arb('2.62780e12')/en]; G=[arb(x) for x in ('1.58425','1.28733','0.62223','1.35692')+tuple(core[1:])]
        r1=arb(10)**arb('14.7')/en; K=[arb('6.80110e-9')*en**(G[0]-1)*e1]
        for i in range(3): K.append(K[-1]*rd[i]**(G[i]-G[i+1]))
        k1=arb(10)**arb(core[0])/c2/en/r1**G[4]*e1
        rt=(K[3]/k1)**(1/(G[4]-G[3])); rs=rd+[rt,r1]; K+=[k1,k1*r1**(G[4]-G[5])]
        a=[arb(0)]
        for i in range(5): a.append(a[-1]+K[i]*rs[i]**(G[i]-1)/(G[i]-1)-K[i+1]*rs[i]**(G[i+1]-1)/(G[i+1]-1))
        f=arb(f); en_=lambda i,r:(1+a[i])*r+K[i]*r**G[i]/(G[i]-1) # energy density at rest-mass density r
        n=sum(1 for i,x in enumerate(rs) if en_(i,x)<f); x,y=1e-3,float(f.mid())
        for _ in range(60): z=(x+y)/2; x,y=(z,y) if en_(n,arb(z))<f else (x,z)
        x=arb(x).mid()
        for _ in range(6): x=(x-(en_(n,x)-f)*x/(K[n]*x**G[n]*G[n]/(G[n]-1)+(1+a[n])*x)).mid()
        r=arb(10)**-30; assert en_(n,x*(1-r))<f and en_(n,x*(1+r))>f; rho0=(x*(1-r)).union(x*(1+r)) # certified root of eps(rho0)=f
        th=lambda i,r:(1+a[i]+G[i]/(G[i]-1)*K[i]*r**(G[i]-1)).log()
        s.hs=[th(i,rs[i]) for i in range(n)]; s.h0=th(n,rho0); s.p0=K[n]*rho0**G[n]; s.e0=f; s.rs=rs[:n]+[rho0]
        s.G=G[:n+1]; s.K=K[:n+1]; s.a=a[:n+1]
    def ser(s,piece,H,n): # Taylor coefficients in t of (p,eps) at h=H-t, orders 0..n
        ctx.cap=n+1; x=arb_series([H,-1])
        if piece==len(s.G):
            E=((x-s.h0)*(s.sl+1)).exp()*(s.e0+s.p0); d=s.e0-s.sl*s.p0; p=(E-d)/(s.sl+1); e=p*s.sl+d
        else:
            G,K,a=s.G[piece],s.K[piece],s.a[piece]; y=(x.exp()-1-a)*((G-1)/(G*K))
            r=(y.log()/(G-1)).exp(); p=(y*r)*K; e=r*(1+a)+p/(G-1)
        f=lambda q:(q.coeffs()+[arb(0)]*(n+1))[:n+1]
        return f(p),f(e)
    def tm(s,piece,H,T): # Taylor models of p, eps at h=H-T s
        n=C.N; p,e=s.ser(piece,H,n-1); P,E=s.ser(piece,(H-T).union(H),n); pw=[arb(1)]
        for _ in range(n): pw.append(pw[-1]*T)
        return TM(arb_poly([x*y for x,y in zip(p,pw)]),P[n]*pw[n]),TM(arb_poly([x*y for x,y in zip(e,pw)]),E[n]*pw[n])
def fix(phi,Y,N): # polynomial part order by order, then remainder inclusion
    for k in range(1,N+1):
        C.N=k; Y=phi([J([TM(arb_poly(x.co()[:k])) for x in y.a]) for y in Y],k)
        Y=[J([TM(x.c) for x in y.a]) for y in Y]
    C.N=N; Z=phi(Y,N); g=[[None]*len(y.a) for y in Y]; f=arb(2)
    for it in range(8):
        W=[J([TM(x.c,(z.r*f).union(-z.r*f)+arb(0,1e-32)) for x,z in zip(y.a,zz.a)]) for y,zz in zip(Y,Z)]
        Z=phi(W,N)
        if all(inside(z.r,v.r) for zz,vv in zip(Z,W) for z,v in zip(zz.a,vv.a)): return Z
    return None
class Fail(Exception): pass
def trunc(j,k): return J([TM(arb_poly(x.co0(k))) for x in j.a])
def step(eos,piece,H,T,Y0,N): # general step h: H -> H-T
    C.N=N; p,e=eos.tm(piece,H,T); n=len(Y0[0]); z=[cst(arb(0)) for _ in range(n-1)]
    def phi(Y,k):
        cut=(lambda q:q) if k==N else (lambda q:TM(arb_poly(q.c.coeffs()[:k])))
        P=J([cut(p).sc(4*PI)]+z); E=J([cut(e).sc(2*PI)]+z); u,w=Y
        one=J([cst(arb(1))]+z)
        F=((one-(u*w).sc(arb(2)))*(P+w).inv()).sc(2*T)
        G=(E-w.sc(arb(1.5)))*F*u.inv()
        A,B=F.avg().xs(),G.avg().xs()
        return [J([TM(arb_poly([Y0[q][i]]))+X.a[i] for i in range(n)]) for q,X in ((0,A),(1,B))]
    return fix(phi,[J([cst(v) for v in Y0[0]]),J([cst(v) for v in Y0[1]])],N)
def centre(eos,piece,th,h1,N,Jn): # regular centre: h=theta(1-s)+h1 s, s in [0,1]
    C.N=N; L=th-h1; p,e=eos.tm(piece,th,L); z=[cst(arb(0)) for _ in range(Jn-1)]
    C.N=N; b0,b=eos.ser(piece,th,N+1); B0,B=eos.ser(piece,h1.union(th),N+2); b0,b=b0+[arb(0)]*3,b+[arb(0)]*3; q=arb(1); c1=[];c2=[];d1=[]
    for k in range(N): c1.append(-(k+1)*b[k+1]*q); d1.append(-(k+1)*b0[k+1]*q); c2.append((k+1)*(k+2)*b[k+2]*q if k<N-1 else (k+1)*(k+2)*B[k+2]*q); q=q*L
    eh=TM(arb_poly(c1),-(N+1)*B[N+1]*q); ph=TM(arb_poly(d1),-(N+1)*B0[N+1]*q); ehh=TM(arb_poly(c2),(N+1)*(N+2)*B[N+2]*q) # d/dh of eps, p; d2/dh2 of eps along h=theta-L s
    oms=TM(arb_poly([arb(1),arb(-1)])); Lj=[L,arb(1)][:Jn]
    pj=[p,ph*oms][:Jn]; ej=[e,eh*oms][:Jn]; esj=J([eh.sc(-L),eh.sc(arb(-1))+(ehh*oms).sc(-L)][:Jn])
    pj=J(pj).sc(4*PI); ej=J(ej); LJ=J([cst(x) for x in Lj])
    def phi(Y,k):
        cut=(lambda q:q) if k==N else (lambda q:J([TM(arb_poly(x.c.coeffs()[:k])) for x in q.a]))
        P,E,ES,LL=cut(pj),cut(ej),cut(esj),cut(LJ); U,w=Y; one=J([cst(arb(1))]+z)
        U2=((one-(LL*U*w).xs().sc(arb(2)))*(P+w).inv()).sc(arb(2)).avg()
        q=U2.sqrt(); q3=q*U2
        w2=(E-(q3.inv()*(ES*q3).avg(2.5)).xs()).sc(4*PI/3)
        return [U2,w2]
    p00,e00=p.co()[0],e.co()[0]
    R=fix(phi,[J([cst(2/(4*PI*(p00+e00/3)))]+z),J([cst(4*PI/3*e00)]+z)],N)
    if R is None: raise Fail('centre')
    U,w=R; U=LJ*U; return [[x.rng_end() for x in U.a],[x.rng_end() for x in w.a]]
TM.rng_end=lambda s:sum(s.c.coeffs(),arb(0))+s.r
def val(R): return [[x.rng_end() for x in y.a] for y in R]
def outward(eos,piece,H,Y,D,YC,d,N,tol,hcut,T0=0.05):
    # Y=[u,w] box, D=theta-derivatives of (u,w) or None, YC=trajectory of the centre parameter, d=theta-centre
    T=T0; steps=0; o,z=arb(1),arb(0); pt=(YC is Y)
    while True:
        end=(eos.hs+[eos.h0])[piece-1] if piece>0 else hcut
        while True:
            sing=abs(float(H)-float((1+eos.a[piece]).log())) if piece<len(eos.G) else 9.
            t=min(T,0.3*sing); last=False; rem=float(H)-float(end)
            if t>=0.999*rem: Tb=H-end; last=True
            elif t>0.6*rem: Tb=arb(rem/2)
            else: Tb=arb(t)
            R=None
            try:
                R=step(eos,piece,H,Tb,[[Y[0]],[Y[1]]] if (pt and D is None) else [[Y[0].union(YC[0]),o,z],[Y[1].union(YC[1]),z,o]],N) # union: the segment from the centre must lie in the box
                if R is not None and not pt:
                    mc=[y.mid() for y in YC]; RC=step(eos,piece,H,Tb,[[mc[0]],[mc[1]]],N); R=None if RC is None else R
            except (AssertionError,ValueError): R=None
            err=1e9 if R is None else max(float(abs(R[q].a[0].r).upper())/float(abs(Y[q]).lower()) for q in (0,1))
            if float(Tb)<1e-11*float(H) and not last: raise Fail('small step')
            if err>tol*50:
                T=float(Tb)*max(.3,min(.8,(tol/err)**(1/N)));  continue
            break
        if R is None: raise Fail('step')
        V=val(R); C.N=N
        if D is not None or not pt:
            M=[v[1:] for v in V]
            if D is not None: D=[m[0]*D[0]+m[1]*D[1] for m in M]
        if pt: Y=YC=[v[0] for v in V]
        else:
            rc=[v[0] for v in val(RC)]
            YN=[rc[i]+M[i][0]*(YC[0]-mc[0])+M[i][1]*(YC[1]-mc[1]) for i in (0,1)]; q=[y-c for y,c in zip(Y,YC)]; YC=YN
            Y=[V[i][0].intersection(YC[i]+M[i][0]*q[0]+M[i][1]*q[1]) for i in (0,1)]
            if D is not None: Y=[Y[i].intersection(YC[i]+D[i]*d) for i in (0,1)]
        if any(float(y.rad())>.3*abs(float(y.mid())) for y in Y): raise Fail('wide')
        H=end if last else H-Tb; steps+=1
        T=float(Tb)*min(1.6,max(.5,(tol/max(err,1e-40))**(1/N))) if not last else max(T,float(Tb))
        if last:
            if piece==0: return Y,D,YC,steps
            piece-=1
SUB=16; HCUT=arb('1e-4') # crust layer with h<HCUT is replaced by the bounds in fin()
def star(eos,th,der=True,N=18,tol=1e-24,hcut=None,frac=0.12):
    """returns M (ball over the whole parameter box), dM/dh_c or None, r at the end level, steps"""
    hcut=eos.h0 if not eos.G else (HCUT if hcut is None else hcut); l=float(lo(th)); C.N=N
    piece=len(eos.G) if l>=float(lo(eos.h0)) else sum(1 for x in eos.hs if float(x.upper())<=l+1e-15*l)
    base=float((eos.hs+[eos.h0])[piece-1]) if piece>0 else 0.
    if piece<len(eos.G) and float(eos.G[piece])>1: base=max(base,float((1+eos.a[piece]).log()))
    if l-base<1e-9*l: raise Fail('edge')
    for _ in range(9):
        L=min(frac*(l+.05),.3*l,0.5*(l-base))
        try:
            h1=arb(l-L); c=th.mid(); d=th-c; rad=th-c; big=float(th.rad())>0; X=None
            for i in range(SUB if big else 1): # sub-boxes of the parameter for the start at the centre only
                ti=c+rad.upper()*(arb(2*i+1-SUB)/SUB+arb(0,1)/SUB*arb('1.000001')) if big else th
                Z=centre(eos,piece,ti,h1,N,2 if der else 1); X=Z if X is None else [[x.union(y) for x,y in zip(q,r)] for q,r in zip(X,Z)]
            Y=[x[0] for x in X]; D=[x[1] for x in X] if der else None
            if big:
                YC=[x[0] for x in centre(eos,piece,c,h1,N,1)]
                if der: Y=[Y[i].intersection(YC[i]+D[i]*d) for i in (0,1)]
            else: d=arb(0); YC=Y
            break
        except (Fail,AssertionError,ValueError): frac/=2
    else: raise Fail('centre')
    Y,D,YC,st=outward(eos,piece,h1,Y,D,YC,d,N,tol,hcut); return fin(eos,Y,D,YC,d,hcut)+(st,)
def fin(eos,Y,D,YC,d,hcut):
    m=lambda y:y[1]*y[0]*y[0].sqrt()
    M=m(Y); dM=None
    if D is not None: q=Y[0].sqrt(); dM=q*(Y[1]*D[0]*1.5+Y[0]*D[1]); M=M.intersection(m(YC)+dM*d)
    r=Y[0].sqrt()
    if eos.G: # layer below h_cut: 0 <= dm <= 4 pi R^4 p_cut/m, 0 <= 1/r-1/R <= h_cut/m
        P,_=eos.ser(0,hcut,0); R=1/(1/r-hcut/M); t=(4*PI*R**4*P[0]/M*I01).union(arb(0)); M=M+t; r=r.union(R); C.tail=float(hi(t)) # C.tail: mass of the layer; dM is the derivative of the mass WITHOUT the layer
    else: C.tail=0.
    return M,dM,r
def cap(eos,hP,ua,ub,N=12,tol=1e-8):
    """constant density eps(P) for p>P: core u0 in [ua,ub]; returns upper bound ball of the final mass"""
    k=len(eos.G); p,e=eos.ser(k,hP,0); p,e=p[0],e[0]; hcut=HCUT if eos.G else eos.h0; C.N=N
    if ua>0:
        u=arb(ua).union(arb(ub)); w=4*PI/3*e; c=u.mid(); Y=[u,w]; D=[arb(1),arb(0)]; YC=[c,w]; d=u-c; H=hP
    else:
        t=arb('0.002'); H=hP-t; p1,e1=eos.ser(k,H,0); pp=p.union(p1[0]); W=4*PI/3*e.union(e1[0]); den=4*PI*pp+W
        u=arb(0).union(arb(ub)+2*t/den); u=arb(0).union(arb(ub))+t*(2*(1-2*u*W)/den); Y=[u,W]; D=None; YC=[u.mid(),W.mid()]; d=None
    Y,D,YC,st=outward(eos,k,H,Y,D,YC,d,N,tol,hcut,T0=.01); return fin(eos,Y,D,YC,d,hcut)[0]

def crude(eos,a,b,N=12,tol=1e-10,t=1e-3):
    """h_c anywhere in [a,b], a piece boundary may lie inside; first drop with constant bounds"""
    al,bh=float(lo(a)),float(hi(b)); h1=arb(al*(1-t)); k=len(eos.G); L=eos.hs+[eos.h0]
    if not eos.G: pl=ph=0
    else: pl=sum(1 for x in L if x<h1); ph=sum(1 for x in L if float(lo(x))<=bh)
    p1,e1=eos.ser(pl,h1,0); p2,e2=eos.ser(ph,arb(bh),0); P=p1[0].union(p2[0]); W=4*PI/3*e1[0].union(e2[0]); den=4*PI*P+W; dt=arb(al).union(arb(bh))-h1
    ut=(dt*2/den).union(arb(0)); u=dt*(2*(1-2*ut*W)/den); Y=[u,W]; C.N=N; hcut=HCUT if eos.G else eos.h0
    Y,D,YC,st=outward(eos,pl,h1,Y,None,[u.mid(),W.mid()],None,N,tol,hcut,T0=t*al); return fin(eos,Y,D,YC,None,hcut)[0]
