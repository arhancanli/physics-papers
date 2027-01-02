"""The inequalities of Section 9 of the paper (this program is part of the proof). Names as in the paper.
Every quantity is an UPPER bound of a non-negative number; every operation is rounded up (class Up), energies are rounded down.
Number states: operators are normal-ordered polynomials in a*, a with exact integer coefficients; absolute values are taken between different powers of
kappa only, so a bound at kappa_0 holds for all kappa <= kappa_0. Coherent states: closed formulas in u = |sin(kappa x)|/kappa and y = |Im z|, on boxes up to
(u^2+y^2)^(1/2) = 20 and, for every direction, formulas of degree <= 2 beyond that (their quotient by the energy does not grow along a ray).
The certificate is a list of six numbers per point; the program verifies that they satisfy all inequalities.
Usage: python bounds.py            verifies both points of the theorem, then the controls that must be refused
       python bounds.py find       finds the six numbers by iteration and writes certificate_bounds.json"""
import os, sys, math, json, resource
from fractions import Fraction as Fr
import numpy as np
INF=np.inf; NX=np.nextafter; fact=math.factorial
def upf(x):
    if isinstance(x,float): return x
    f=float(x)
    while Fr(f)<Fr(x): f=math.nextafter(f,INF)
    return f
def dnf(x):
    f=float(x)
    while Fr(f)>Fr(x): f=math.nextafter(f,-INF)
    return f
class Up:
    __slots__=('v',)
    def __init__(s,v): s.v=v
    def __add__(s,o): return Up(NX(s.v+(o.v if isinstance(o,Up) else upf(o)),INF))
    __radd__=__add__
    def __mul__(s,o): return Up(NX(s.v*(o.v if isinstance(o,Up) else upf(o)),INF))
    __rmul__=__mul__
    def div(s,lo): return Up(NX(s.v/lo,INF))                       # lo: lower bound of the divisor
def umax(*a):
    r=a[0].v
    for b in a[1:]: r=np.maximum(r,b.v)
    return Up(r)
def fup(x): return NX(x*(1+4e-15),INF)                              # library functions are trusted to 4e-15 (relative)
def root(a): return Up(float(fup(math.sqrt(a.v))))
NM=42; TAIL=1e-12; COMP=1e5                                         # powers of X kept; bound of everything beyond; see cross()
def Xn(n): return {(n-i,i):math.comb(n,i) for i in range(n+1)}      # :X^n: as {(p,i): coefficient of a*^p a^i}
def leftY(P):
    R={}
    for (p,i),c in P.items():
        for k,z in (((p,i+1),c),((p-1,i),c*p),((p+1,i),-c)):
            if z: R[k]=R.get(k,0)+z
    return R
def plus(P,c): R=dict(P); R[(0,0)]=R.get((0,0),0)+c; return R
OPS=('X','Y','S','R','C','YC','V1','V2','V3','V4')
class Norm:
    """Weights: |k> has G^k for 1<=k<=K0, a coherent state W*exp(sig*max(0,u-u0)); tables of the norms n_O and of the vacuum parts z_O."""
    def __init__(s,lam,om,G,K0=19,r1=Fr(23,10),nR=150,nP=40,Rmax=20.,sig=0.,u0=99.):
        s.sig,s.u0,s.G,s.K0,s.r1=sig,u0,Fr(G),K0,float(r1); s.lam=Fr(lam)
        s.k0=float(fup(math.sqrt(1/(2*float(s.lam))))); s.k=Up(s.k0); s.eps0=dnf(1-Fr(1,4)/s.lam)      # exp(-kappa^2/2) >= 1-1/(4 lambda)
        r=np.linspace(0,s.r1,2301); lo,hi=r[:-1],r[1:]                # W: a coherent state with |z| <= r1, written in number states, has norm <= W
        A=sum(hi**k*float(s.G)**k/math.sqrt(fact(k)) for k in range(1,K0+1)); T=sum((hi*math.sqrt(math.e/k))**k*s.circ(math.sqrt(k)) for k in range(K0+1,120))
        e=np.exp(-lo**2/2)*(1+1e-12); s.W=float(np.max(A*e/(1-T*e-1e-30))*(1+1e-10)); assert np.max(T*e)<.5
        s.boxes(nR,nP,Rmax); s.polys(); s.cache={}
    def circ(s,r):                                                   # mean of exp(sig*max(0,|Re|-u0)) over the circle of radius r
        if s.sig==0 or r<=s.u0: return 1.
        th=np.linspace(0,math.pi/2,801)[:-1]; return float(np.mean(np.exp(s.sig*np.maximum(0,r*np.cos(th)-s.u0)))*(1+1e-12))
    def grow(s,r):                                                   # mean of exp(sig*max(0,Re)) over the circle of radius r
        if s.sig==0: return 1.
        th=np.linspace(0,math.pi/2,801)[:-1]; return float((.5+.5*np.mean(np.exp(s.sig*r*np.cos(th))))*(1+1e-12))
    def wt(s,j): return upf(s.G**j) if j<=s.K0 else float(fup((2*math.pi*j)**.25*math.exp(1/(24*j))*s.W*s.circ(math.sqrt(j))))   # circle of radius j^(1/2), Stirling
    def boxes(s,nR,nP,Rmax):
        R=np.geomspace(.93*s.r1,Rmax,nR+1); ps=np.linspace(0,math.pi/2,nP+1)
        Rl,pl=[z.ravel() for z in np.meshgrid(R[:-1],ps[:-1],indexing='ij')]; Rh,ph=[z.ravel() for z in np.meshgrid(R[1:],ps[1:],indexing='ij')]
        far=np.concatenate([np.zeros(len(Rl),bool),np.ones(nP,bool)]); q=np.full(nP,Rmax); Rl,Rh,pl,ph=[np.concatenate(z) for z in ((Rl,q),(Rh,q),(pl,ps[:-1]),(ph,ps[1:]))]
        u=fup(Rh*np.cos(pl)); y=fup(Rh*np.sin(ph)); t=np.minimum(1,NX(s.k0*u,INF))
        x=np.where(t<1,fup(np.arcsin(np.minimum(t,1))/(s.k0*(1-1e-15))),fup(math.pi/2*u)); x=np.where(far,fup(math.pi/2*u),np.minimum(x,fup(math.pi/2*u))); t=np.where(far,1.,t)
        ok=far|(x**2+y**2>=s.r1**2*(1-1e-12)); s.u,s.y,s.x,s.t,s.far,Rl,pl,ph=[z[ok] for z in (u,y,x,t,far,Rl,pl,ph)]
        s.En=Rl**2*(s.eps0+(1-s.eps0)*np.sin(pl)**2)*(1-1e-13); s.r=np.maximum(s.r1,Rl)*(1-1e-15); s.ulo=np.maximum(Rl*np.cos(ph)*(1-1e-13),0)
    def polys(s):
        kp=[Up(1.)]
        for n in range(NM+4): kp.append(kp[-1]*s.k)
        J=range(NM//2); f=lambda n: Fr(1,fact(n)); s.O={'X':[(Up(1.),Xn(1))],'Y':[(Up(1.),{(0,1):1,(1,0):-1})],
         'S':[(kp[2*j]*f(2*j+1),Xn(2*j+1)) for j in J],'R':[(kp[2*j-1]*f(2*j),Xn(2*j)) for j in J if j],'C':[(kp[2*j]*f(2*j),Xn(2*j)) for j in J],
         'YC':[(kp[2*j]*f(2*j),leftY(Xn(2*j))) for j in J],'V1':[(kp[2]*Fr(1,8),Xn(2))]+[(kp[2*j-2]*(f(2*j)/2),Xn(2*j)) for j in J if j>1],'V2':[(Up(1.),Xn(2))],
         'V3':[(kp[2*j]*f(2*j+1),plus(leftY(Xn(2*j+1)),-1 if j==0 else 0)) for j in J],'V4':[(kp[2*j]*f(2*j),plus(leftY(leftY(Xn(2*j))),1 if j==0 else 0)) for j in J]}
        u,y,x,t=Up(s.u),Up(s.y),Up(s.x),Up(s.t); one=Up(np.ones_like(s.u)); sn=Up(np.minimum(1.,2*s.t)); M=30      # |sin 2 kappa x| <= sn
        mulY=lambda c:[(2*y*c[m] if m<len(c) else 0*one)+((m+1)*c[m+1] if m+1<len(c) else 0)+(c[m-1] if m else 0) for m in range(len(c)+1)]
        Sc=[2*u]+[kp[m-1]*f(m)*(one if m%2 else sn) for m in range(1,M)]; Rc=[2*u*t]+[kp[m-1]*f(m)*(sn if m%2 else one) for m in range(1,M)]
        Cc=[one]+[kp[m]*f(m)*(sn if m%2 else one) for m in range(1,M)]; V3=mulY(Sc); V3[0]=2*y*Sc[0]+2*t*t; V4=mulY(mulY(Cc)); V4[0]=V4[0]+1
        V1=[0*one,0*one,(kp[2]*Fr(1,2)+2*t*t)*Fr(1,4),kp[1]*Fr(1,12)*sn]+[kp[m-2]*(f(m)/2)*(sn if m%2 else one) for m in range(4,M)]
        s.D={'X':[2*x,one],'Y':[2*y,one],'S':Sc,'R':Rc,'C':Cc,'YC':mulY(Cc),'V1':V1,'V2':[4*x*x,4*x,one],'V3':V3,'V4':V4}                 # coefficients of (a*-conj z)^m
        s.leak=Up(fup(s.u**2*np.minimum(1,s.k0**2*(math.pi/2)**2*s.u**2)+s.y*s.k0**2*(s.x/2+2*s.x**3/3)))*Up(fup(np.exp(-s.r**2/2)))      # component along |0> that the free motion leaves
    def number(s,name):                                              # on |k>, k=0..K0: norm outside |0>, part along |0>
        if name not in s.cache:
            T=np.zeros(s.K0+1); Z=np.zeros(s.K0+1)
            for k in range(s.K0+1):
                tot=Up(0.); z=Up(0.); wk=dnf(s.G**k)
                for cf,P in s.O[name]:
                    by={}
                    for (p,i),c in P.items():
                        if i<=k: by[p-i]=by.get(p-i,0)+c*(fact(k)//fact(k-i))
                    for d,c in by.items():
                        if c:
                            val=cf*Up(float(fup(float(abs(c)))))*Up(float(fup(math.sqrt(float(Fr(fact(k+d),fact(k)))))))
                            if k+d: tot=tot+val*Up(s.wt(k+d))
                            else: z=z+val
                T[k]=tot.div(wk).v; Z[k]=z.div(wk).v
            s.cache[name]=(T,Z)
        return s.cache[name]
    def part(s,rt):                                                  # part of the circle of radius rt around z that lies outside |Re| <= pi/(2 kappa): arccos(d/rt)/pi, d = distance from z
        d=np.arccos(np.minimum(1,s.k0*s.u*(1+1e-14)))/s.k0*(1-1e-13); d=np.where(s.far,0.,d); return np.where(d>=rt,0.,fup(np.arccos(np.minimum(1,d/rt*(1-1e-14)))/math.pi))
    def coherent(s,name,w0,chi):                                     # norm (with refill w0) and its part that crosses |A| = pi; both divided by the weight of |z>
        N=Up(np.zeros_like(s.u)); K=Up(np.zeros_like(s.u)); a=w0.v/s.W; more=Up(float(NX(chi.v-1,INF)))
        for m,cm in enumerate(s.D[name]):
            if m==0: N=N+cm*Up(fup(1+a*np.exp(-s.r**2/2)*(1+1e-14))); continue
            rt=math.sqrt(m); vac=fup(np.exp(-np.maximum(0,s.r-rt)**2/2*(1-1e-14))); pm=float(fup(math.exp(m/2+math.lgamma(m+1)-m/2*math.log(m))*(1+1e-12)))
            z=cm*Up(fup(pm*(np.where(s.far|(s.u+rt>s.u0),s.grow(rt),1.)+a*vac*(1+1e-14))))
            zz=z*Up(s.part(rt)); N=N+z+zz*more; K=K+zz*chi*(1 if m<=8 else COMP)
        return N+TAIL,K+TAIL
def system(nm,pt,U0,Uo,U1=0.,Uf=0.,hi=None,only=None,probe=None):
    """Left sides of the inequalities for U_0, U_o, U_1, U_f. hi=None: the second norm, S_0 only. Otherwise hi=(bound of S_0 in the second norm, that norm).
    only, probe: for events.py (one group of terms of the generator alone; the named terms)."""
    on=lambda g:only is None or g==only; H=Fr(1,2); q=1/Fr(pt['om'])**2; c=Fr(pt['c1']); c2=Fr(pt['rho'])*c; c4=c*c/2; eta=Fr(pt['eta']); e0=dnf(Fr(pt['e0'])); wf=Fr(21,20); lo=hi is not None
    U0,Uo,U1,Uf=[Up(float(z)) for z in (U0,Uo,U1,Uf)]; U=U0+U1; mu=H*U0+H*Uo+U1; w0=1+mu; ch=1+Uf.div(4*e0); chi=ch*ch; chi=chi*chi; chi=chi*chi*Up(upf(wf**4)) if lo else Up(1.)
    En=np.arange(1,nm.K0+1).astype(float); En2=np.maximum(En,2.); Ec=nm.En; W=nm.W; al=Up(fup(np.exp(-nm.r**2/2))); kpi=Up(float(fup(nm.k0/math.pi)))
    sup=lambda f:umax(Up(float(np.max(f[0].div(En).v))),Up(float(np.max(f[1].div(Ec).v)))); each=lambda g:(g(n,0),g(n,1)); n={};z={};n0={};K={}
    for o in OPS:                                                     # n_O, z_O on (number states, coherent states); n_O(0); crossing part
        T,Z=nm.number(o); t=Up(T)+Up(Z)*w0+TAIL; zz=Up(Z)*w0+TAIL; n0[o]=Up(t.v[0]); N,K[o]=nm.coherent(o,w0,chi); N=N+(al*n0[o]).div(W); v=(N*w0).div(W)
        if o=='V1': lk=(nm.leak*w0).div(W); N=N+lk; v=v+lk
        n[o]=(Up(t.v[1:]),N); z[o]=(Up(zz.v[1:]),v)
    def Phi(f,marks=None):                                            # Phi: integral over the families through one bond
        a=sup(f); a2=umax(Up(float(np.max(f[0].div(En2).v))),Up(float(np.max(f[1].div(Ec).v)))); return a2*U0+Up(np.maximum(NX(a.v-a2.v,INF),0))*Uo+a*U1 if marks is None else a*marks
    prod=lambda f,g:(f[0]*g[0],f[1]*g[1]); add=lambda f,g:(f[0]+g[0],f[1]+g[1]); sc=lambda s_,f:(f[0]*s_,f[1]*s_); mxx=lambda f,g:(umax(f[0],g[0]),umax(f[1],g[1]))
    P={o:n0[o]+Phi(n[o]) for o in OPS}; Zt={o:Phi(z[o]) for o in OPS}; Zt['C']=Zt['C']+w0; sg={o:root(sup(prod(n[o],n[o]))) for o in OPS}; sz={o:root(sup(prod(z[o],z[o]))) for o in OPS}
    EV=[(6*q,'X','X'),(5*c,'S','Y'),(5*c,'Y','S'),(10*c4,'YC','Y'),(10*c4,'Y','YC')]; OD=[(5*c2,'R','Y'),(5*c2,'Y','R')]; EV,OD=[[e for e in l if on('.'.join(sorted(e[1:])))] for l in (EV,OD)]; PAIRS=EV+OD; c3=c4 if on('C.Y.Y') else Fr(0); c1b=1 if on('one') else Fr(0)
    one=lambda a:(a['V1']+q*a['V2']+c*a['V3']+c4*(a['V4']+Fr(1,10)))*c1b; onef=lambda a:tuple(one({o:a[o][i] for o in OPS}) for i in (0,1))
    total=lambda l:sum(l[1:],l[0]) if l else Up(0.); tf=lambda l:(total([f[0] for f in l]),total([f[1] for f in l]))
    PP=P['Y']*P['Y']+Phi(prod(n['Y'],n['Y'])); Cs=umax(Up(float(np.max(n['C'][0].v))),Up(float(np.max(n['C'][1].v))),P['C'])*(1+U)
    # cost k of an excited bond; r: terms that end with the bond in the vacuum; B: creation from the vacuum
    k=tf([onef(n)]+[sc(Up(upf(x)),mxx(sc(P[b],n[a]),sc(H,prod(n[a],n[a])))) for x,a,b in PAIRS]+[sc(50*c3*PP,n['C']),sc(100*c3*Cs,mxx(sc(P['Y'],n['Y']),sc(H,prod(n['Y'],n['Y']))))])
    jt=lambda a,b:sz[a]*sg[b]
    VR=one(Zt)+total([x*(Zt[a]*P[b]+H*U*jt(a,b)) for x,a,b in PAIRS])+2*c3*(25*Zt['C']*PP+50*Cs*(Zt['Y']*P['Y']+U*jt('Y','Y')))
    B=one(n0)+total([x*n0[a]*P[b] for x,a,b in PAIRS])+2*c3*(25*n0['C']*PP+50*Cs*n0['Y']*P['Y'])
    kpi=kpi*(1 if on('v.X') else Fr(0)); fk=sc(kpi*Uf,n['X']); rf=kpi*Uf*(Zt['X']+umax(Up(float(np.max(z['X'][0].v))),Up(float(np.max(z['X'][1].v))))); VR=VR+rf      # rf: a bond next to a face of a family ends in the vacuum
    def marked(Um):                                                   # M: terms with at least one marked family that is not the family of the bond i itself
        Pm={o:Phi(n[o],Um)+Um*Zt[o] for o in OPS}; Zm={o:Phi(z[o],Um) for o in OPS}; PPm=2*P['Y']*Pm['Y']+Phi(prod(n['Y'],n['Y']),Um)
        b0=total([x*n0[a]*Pm[b] for x,a,b in PAIRS])+2*c3*(25*n0['C']*PPm+50*n0['Y']*(Cs*Pm['Y']+P['Y']*Pm['C']))
        km=tf([sc(Pm[b]*x,n[a]) for x,a,b in PAIRS]+[sc(50*c3*PPm,n['C']),sc(100*c3*Cs*Pm['Y'],n['Y']),sc(100*c3*Pm['C'],mxx(sc(P['Y'],n['Y']),sc(H,prod(n['Y'],n['Y']))))]+
              [sc(Um,tf([onef(z)]+[sc(P[b]*x,z[a]) for x,a,b in PAIRS]+[sc(50*c3*PP,z['C']),sc(100*c3*Cs*P['Y'],z['Y'])]))])
        same=Um*(total([x*jt(a,b) for x,a,b in PAIRS])+100*c3*Cs*2*jt('Y','Y'))
        vr=one(Zm)+total([x*(Zm[a]*P[b]+Zt[a]*Pm[b]+H*Um*jt(a,b)+H*Um*U*(sz[a]*sz[b])) for x,a,b in PAIRS])+2*c3*(25*(Zt['C']*PPm+Zm['C']*PP)+50*(Cs*(Zm['Y']*P['Y']+Zt['Y']*Pm['Y']+Um*jt('Y','Y'))+Zt['Y']*P['Y']*Pm['C']))
        return b0+U*(sup(km)+same+vr)
    Q0=sup(k)
    newU0=B+(Q0+VR)*U0
    newUo=marked(Uo)+(Q0+VR)*Uo+total([x*n0[a]*P[b] for x,a,b in OD])+U0*((sup(tf([sc(Up(upf(x)),mxx(sc(P[b],n[a]),sc(H,prod(n[a],n[a])))) for x,a,b in OD])) if OD else Up(0.))+total([x*(Zt[a]*P[b]+H*U*jt(a,b)) for x,a,b in OD]))
    if not lo: return (newU0.v,newUo.v),dict(Q=float(Q0.v),W=W)
    # crossing of the barrier
    Uh,nh=hi; um=math.cos(nm.k0*math.sqrt(8))/nm.k0*(1-1e-12); assert nh.sig*max(0,um-nh.u0)<math.log(COMP)
    rel=Up(fup(np.exp(-nh.sig*np.maximum(0,np.maximum(nm.ulo,um)-nh.u0))*(W/nh.W))); rE=np.sqrt(Ec)*(1-1e-15); mt=lambda a:Up(float(np.max(a.v)))
    mass=lambda f,E:Up(float(Uh))*mt((f*rel).div(E))+U1*mt(f.div(E)); Kt={o:mass(K[o],Ec) for o in OPS}; Kr={o:mass(K[o],rE) for o in OPS}; K0C=mass(K['C'],np.ones_like(Ec)); top=lambda f:umax(*[Up(float(np.max(g.v))) for g in f])
    sC=top(n['C']); FY=Phi(n['Y']); syy=sg['Y']*sg['Y']; XM=2*(Kt['Y']*P['Y']+H*Kr['Y']*sg['Y']); XO=Kt['C']*P['Y']+H*Kr['C']*sg['Y']+Kt['Y']*(P['C']+sC)      # three bonds, one of the two partners crosses: partners of a middle, of an outer bond
    cross=lambda s_:one(Kt)+total([x*(Kt[a]*P[b]+s_*Kr[a]*sg[b]) for x,a,b in PAIRS])+c3*(25*(Kt['C']*PP+2*s_*Kr['C']*sg['Y']*P['Y']+s_*syy*K0C)+50*(Kt['Y']*(P['Y']*(P['C']+sC)+sC*FY)+s_*Kr['Y']*sg['Y']*(P['C']+sC)))+kpi*Kt['X']*Uf+2*Fr(1,Fr(pt['om']))*U1*mt(K['X'].div(rE))*(1 if on('v.X') else Fr(0))
    CR=cross(H); CRs=cross(Fr(1))                                     # crossing at one given bond; summed over the members of a family
    b1=total([x*n0[a]*Kt[b] for x,a,b in PAIRS])+c3*(25*n0['C']*XM+50*n0['Y']*XO)
    k1=tf([sc(Kt[b]*x,n[a]) for x,a,b in PAIRS]+[sc(25*c3*XM,n['C']),sc(50*c3*(Kt['Y']*(P['C']+sC)+H*Kr['C']*sg['Y']),n['Y']),sc(50*c3*Kt['C'],mxx(sc(P['Y'],n['Y']),sc(H,prod(n['Y'],n['Y']))))])
    v1=total([x*(Zt[a]*Kt[b]+H*sz[a]*Kr[b]) for x,a,b in PAIRS])+c3*(25*(Zt['C']+top(z['C']))*XM+50*(Zt['Y']*(XO+sC*Kt['Y'])+H*(sz['Y']*(Kr['C']*P['Y']+Kr['Y']*(P['C']+sC))+U*jt('Y','Y')*Kt['C']+top(z['Y'])*Kr['C']*sg['Y'])))
    full=add(add(k,fk),sc(Up(upf(q/eta)),prod(n['X'],n['X']))); Qb=sup(full); fac=(4*CR).div(e0); Q=umax(Qb,4*Up(upf(eta))+fac)
    newU1=marked(U1)+CRs+CR*U+b1+U*(sup(k1)+v1)+kpi*Uf*n0['X']+U*sup(fk)+U0*rf+(Q+VR+fac)*U1          # U0*rf: then refilled by a family without faces
    newUf=4*CR+(Q+VR+CR+fac)*Uf
    # conclusions: gap, sector with one vertex of spin M/2-1, lowest state not zero
    lab=c*(nm.k*P['R']+Fr(pt['rho'])*nm.k*P['S']+Fr(10,9000)*(P['Y']*P['S']+U*sg['Y']*sg['S'])); ex=tf([sc(Up(upf(c))*nm.k,n['R']),sc(Up(upf(c2))*nm.k,n['S']),sc(Up(upf(Fr(10,9000)*c))*(P['Y']+P['S']+1),add(n['Y'],n['S'])),sc(Up(upf(Fr(10,9000)*c)),add(prod(n['Y'],n['Y']),prod(n['S'],n['S'])))])
    gb=[NX(NX(E-f.v,-INF)-VR.v,-INF) for E,f in zip((En,Ec),full)]; gl=min(float(np.min(NX(g-e.v,-INF))) for g,e in zip(gb,ex)); gf=4*(dnf(Fr(e0)*(1-4*eta))-8*CR.v*(1+1e-12))*(1-1e-12); orb=(6*nm.eps0-6*lab.v/dnf(c)*(1+1e-12))*(1-1e-12)
    q0=.5*math.sqrt(2)*nm.k0*(1+1e-14); val=[1.,math.sqrt(2)*q0]+[0]*nm.K0
    for j in range(1,nm.K0): val[j+1]=(math.sqrt(2/(j+1))*q0*val[j]+math.sqrt(j/(j+1))*val[j-1])*(1+1e-14)
    b=min(min(float(nm.G)**j/val[j]*(1-1e-12) for j in range(1,nm.K0+1)),W/1.08*(1-1e-12)); psi=bool(mu.v<=b-1 and Uf.v/(4*e0)*(1+1e-12)<=float(wf)-1)
    d=dict(U0=U0.v,Uo=Uo.v,U1=U1.v,Uf=Uf.v,Uh=float(Uh),W=W,B=B.v,VR=VR.v,CR=CR.v,Q_bond=Qb.v,Q_face=(4*Up(upf(eta))+2*fac).v,Px=P['X'].v,Py=P['Y'].v,Ps=P['S'].v,Pr=P['R'].v,eta_needed=(kpi*P['X']).v,
           bond=min(float(np.min(g)) for g in gb),face=gf,label=orb,mass_bond=mu.v,mass_face=Uf.v/(4*e0),b=b,psi=psi,label_rest=gl)
    d['ok']=bool((kpi*P['X']).v<=dnf(eta) and max(Qb.v,Q.v)<1 and psi and gl>0 and min(d['bond'],gf)>=pt['m'] and orb>=3.9)
    if probe is not None: probe.update(locals())                     # the named terms, for events.py
    return (newU0.v,newUo.v,newU1.v,newUf.v),d
def solve(nm,pt,hi=None):                                            # iteration from 0 for RHS + 1e-7, so that the limit satisfies RHS < U strictly
    st=(0.,)*(2 if hi is None else 4)
    for _ in range(300):
        nw,d=system(nm,pt,*st,hi=hi) if hi else system(nm,pt,*st); nw=tuple(float(x)+1e-7 for x in nw)
        if not all(x<2 for x in nw): return None
        if max(abs(a-b) for a,b in zip(nw,st))<1e-10: return nw
        st=nw
    return None
def check(pt,nR=150,nP=40,cert=None,damage=1.):
    """First find (or take) the six numbers, then check RHS <= U once more: only this last check matters for the proof."""
    a=(pt['lam'],pt['om']); nh=Norm(*a,pt['G2'],nR=nR,nP=nP,sig=pt['sig'],u0=pt['u0']); nl=Norm(*a,pt['G'],nR=nR,nP=nP)
    if cert is None:
        s2=solve(nh,pt); s1=solve(nl,pt,(s2[0],nh)) if s2 else None
        if not s1: return False,'no solution of the inequalities found',None
    else: s2,s1=[[float(x) for x in c] for c in cert]
    s1=[x*damage for x in s1]; r2,d2=system(nh,pt,*s2); r1,d=system(nl,pt,*s1,hi=(s2[0],nh)); sup_=all(x<=y for x,y in zip(r2,s2)) and d2['Q']<1 and all(x<=y for x,y in zip(r1,s1))
    d['solution']=sup_; return bool(sup_ and d['ok']),d,(list(s2),list(s1))
POINTS={'I':dict(lam='18',om='50',c1='396/100000',rho='3/10',e0='1355/10000',G='12/10',eta='83/1000',G2='13/10',sig=1.7,u0=4.,m=.34),       # M = 10^4, densities 0.35 to 0.65
        'II':dict(lam='20',om='50',c1='4/1000',rho='1/2',e0='1365/10000',G='61/50',eta='83/1000',G2='13/10',sig=1.5,u0=4.,m=.34)}         # M = 13334, densities 1/4 to 3/4
if __name__=='__main__':
    F=os.path.join(os.path.dirname(os.path.abspath(__file__)),'certificate_bounds.json'); find='find' in sys.argv; ce={} if find else json.load(open(F))
    show=lambda d:d if isinstance(d,str) else ' '.join('%s=%s'%(a,('%.5g'%b if isinstance(b,float) else b)) for a,b in d.items())
    for name,pt in POINTS.items():
        ok,d,ce[name]=check(pt,cert=ce.get(name)); print(name,'PASSED' if ok else 'REFUSED',show(d),flush=True)
        big={**pt,'c1':str(Fr(pt['c1'])*Fr(6,5))}
        for txt,p,c,dm in (('c1 20 per cent larger, same numbers',big,ce[name],1.),('c1 20 per cent larger, new search',big,None,1.),('numbers 3 per cent smaller',pt,ce[name],.97)):
            if c or 'new' in txt: print('  CONTROL',txt,'PASSED (WRONG)' if check(p,cert=c,damage=dm)[0] else 'refused, as it must be',flush=True)
    if find: json.dump(ce,open(F,'w'))
    print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
