# Certificate for order at fixed hopping (claim 20270101-fixed-hopping-pair-order.md). Interval arithmetic (mpmath iv), exact rationals for
# norms and for the energy of the trial state, exact numbers of closed walks for the lattice integrals. Shares no formula code with explore.py.
import sys
from fractions import Fraction as Fr
from math import comb
from mpmath import iv, mp, mpf, gamma as Gam, pi as Pi, sqrt as msqrt
sys.path.insert(0,__file__.rsplit('/',1)[0]); iv.dps=30; mp.dps=30
I=lambda a,b=None: iv.mpf([iv.mpf(a.numerator)/a.denominator if False else None,None]) if False else (iv.mpf(a.numerator)/a.denominator if isinstance(a,Fr) and b is None else iv.mpf(a) if b is None else iv.mpf([a,b]))
# ---------- 1. exact upper bounds of the one-bond norms (t = 1, J_b = 2, U = 0; for U > 0 y and eta decrease, the others do not depend on U)
def exact_norms(bounds):
    st=range(16); occ=lambda s,a:(s>>a)&1; cnt=lambda s:bin(s).count('1')
    def cell_k():                                   # k at U=0: J S1.S2 + N, J=8/3, modes 0:1up 1:1dn 2:2up 3:2dn
        k=[[Fr(0)]*16 for _ in st]; J=Fr(8,3)
        for s in st:
            z1=Fr(occ(s,0)-occ(s,1),2); z2=Fr(occ(s,2)-occ(s,3),2); k[s][s]+=J*z1*z2+cnt(s)
            # S1+S2- = c0* c1 c3* c2 ; acts on 1dn,2up -> 1up,2dn ; sign from the order 0,1,2,3: c0*c1 and c3*c2 are both free of sign on these states
            if occ(s,1) and not occ(s,0) and occ(s,2) and not occ(s,3): s2=s^0b1111; k[s2][s]+=J/2; k[s][s2]+=J/2
        return k
    k=cell_k(); P=[[Fr(0)]*16 for _ in st]; P[0][0]=Fr(1)
    a,b=0b1001,0b0110                                # singlet (c0*c3* - c1*c2*)|0>: both products are ordered, signs + and -
    P[a][a]=P[b][b]=Fr(1,2); P[a][b]=P[b][a]=Fr(-1,2)
    kP=[sum(k[i][j]*P[j][l] for j in st) for i in st for l in st]; assert not any(kP),"singlet is not in the kernel"
    K=lambda s:None
    # two-cell states (s,r), order of modes: cell 1 then cell 2
    def T(s,r):
        out=[]
        for m in range(4):
            sg=(-1)**(bin(s&((1<<m)-1)).count('1')+cnt(s)+bin(r&((1<<m)-1)).count('1'))
            if not occ(s,m) and not occ(r,m): out.append((s|1<<m,r|1<<m,-sg*(1)))         # c*_1 c*_2
            if occ(s,m) and occ(r,m): out.append((s^1<<m,r^1<<m,+sg*(1)))                  # c_2 c_1 = - c_1 c_2
        return out
    Tm={(s,r):{} for s in st for r in st}
    for s in st:
        for r in st:
            for (x,y,v) in T(s,r): Tm[(x,y)][(s,r)]=Fr(v)
    idx=[(s,r) for s in st for r in st]
    for x in idx:                                     # fix the sign so that T is symmetric
        for y_,v in Tm[x].items():
            assert abs(v)==1
    sym=all(Tm[y_].get(x,0)==v for x in idx for y_,v in Tm[x].items())
    if not sym:
        for x in idx:
            for y_ in list(Tm[x]):
                if cnt(x[0])<cnt(y_[0]): Tm[x][y_]=Tm[y_][x]
    assert all(Tm[y_].get(x,0)==v for x in idx for y_,v in Tm[x].items())
    import numpy as np
    def mat(f): 
        M=np.zeros((256,256),dtype=object)+Fr(0)
        for i,x in enumerate(idx):
            for j,y_ in enumerate(idx):
                v=f(x,y_)
                if v: M[i,j]=v
        return M
    def mul(A,B):
        C=np.zeros((256,256),dtype=object)+Fr(0)
        nzB=[[(j,B[l,j]) for j in np.nonzero(B[l]!=0)[0]] for l in range(256)]
        for i in range(256):
            for l in np.nonzero(A[i]!=0)[0]:
                for j,v in nzB[l]: C[i,j]+=A[i,l]*v
        return C
    d=lambda x,y_:1 if x==y_ else 0
    TT=mat(lambda x,y_:Tm[x].get(y_,0)); PI=mat(lambda x,y_:P[x[0]][y_[0]]*d(x[1],y_[1])); IP=mat(lambda x,y_:P[x[1]][y_[1]]*d(x[0],y_[0])); PP=mul(PI,IP)
    One=mat(d); odd=lambda s:cnt(s)%2
    OI=mat(lambda x,y_:d(x,y_)*odd(x[0])); OE=mat(lambda x,y_:d(x,y_)*odd(x[0])*(1-odd(x[1]))); EO=mat(lambda x,y_:d(x,y_)*odd(x[1])*(1-odd(x[0])))
    GI=One-OI-PI; A=mul(TT,PP)
    # K_b on the range of A: both cells odd; energies 1 or 3 each (U=0) by particle number
    Ki=mat(lambda x,y_:d(x,y_)*odd(x[0])*odd(x[1])*Fr(1,(1 if cnt(x[0])==1 else 3)+(1 if cnt(x[1])==1 else 3)) if odd(x[0])*odd(x[1]) else 0)
    Y=mul(Ki,A); R=mul(mul(One-PP,TT),One-PP)
    def psd(M):                                       # exact: M >= 0 by elimination
        M=M.copy(); act=list(range(256))
        for i in range(256):
            p=M[i,i]; nz=[j for j in range(i+1,256) if M[i,j]!=0]
            if p<0 or (p==0 and nz): return False
            if p==0: continue
            for j in nz:
                f=M[j,i]/p
                for l in nz: M[j,l]-=f*M[i,l]
        return True
    gram=dict(alpha=mul(A.T,A),y=mul(Y.T,Y),r=mul(R,R),mt=mul(mul(mul(EO,TT),OE).T,mul(mul(EO,TT),OE)),cP=mul(mul(TT,PI).T,mul(TT,PI)),
              cG=mul(mul(mul(GI,TT),OI).T,mul(mul(GI,TT),OI)),T=mul(TT,TT))
    for n,g in gram.items():
        ok=psd(bounds[n]**2*One-g); low=psd((bounds[n]-Fr(1,500))**2*One-g)
        print("  norm %-5s <= %.4f exact: %s ; control, .002 less: %s"%(n,float(bounds[n]),ok,low)); assert ok and not low
    h=mul(A.T,Y); ok=psd(2*bounds['eta']*One-h); low=psd(2*(bounds['eta']-Fr(1,500))*One-h); print("  eta_h <= %.4f exact: %s ; control: %s"%(float(bounds['eta']),ok,low)); assert ok and not low
B=dict(alpha=Fr(22883,10000),y=Fr(11206,10000),eta=Fr(12677,10000),r=Fr(35193,10000),mt=Fr(30001,10000),cP=Fr(22883,10000),cG=Fr(35193,10000),T=Fr(40001,10000))
# ---------- 2. polynomial v and lattice sums
s0=Fr(7,20); z=Fr(97,100)
def check_v(v,n=4000):                                # v >= max(0, s0+gamma) on [-1,1] by values and a bound of the derivative
    d1=sum(k*abs(c) for k,c in enumerate(v)); h=Fr(1,n); worst=None
    for i in range(-n,n+1):
        x=Fr(i,n); val=Fr(0)
        for c in reversed(v): val=val*x+c
        m=val-max(Fr(0),s0+x); worst=m if worst is None else min(worst,m)
    d2=sum(k*(k-1)*abs(c) for k,c in enumerate(v))
    return worst, d2*h*h/2, d1*h                      # between grid points: value >= linear interpolation - d2 h^2/8
NN=1500
def walks():
    E=[Fr(0)]*(NN+1)
    for k in range(NN//2+1):
        s=sum(comb(k,j)**2*comb(2*j,j) for j in range(k+1)); E[2*k]=(comb(2*k,k)*s,6**(2*k))
    return [I(0) if not isinstance(e,tuple) else I(Fr(*e)) for e in E]
def sums():
    E=walks(); zz=I(z); d=[I(1),(1-zz)/2]
    for n in range(1,NN): d.append(((1-zz)*(n+I(Fr(1,2)))*d[n]+zz*n*d[n-1])/(n+1))
    W=msqrt(6)/(32*Pi**3)*Gam(mpf(1)/24)*Gam(mpf(5)/24)*Gam(mpf(7)/24)*Gam(mpf(11)/24)
    W=W*1 if abs(W-mpf('1.5163860591'))<1e-9 else None
    tail=I(W)+I(-1e-20,1e-20)-sum(E); assert tail.a>0
    return E,d,tail
CACHE={}
def expect(N,E,d,tail):                               # E[ N(gamma) ((1-gamma)(1+z gamma))^(-1/2) ], N a polynomial with interval coefficients
    N1=sum(N); M=[]; acc=I(0)                         # N = N(1) + (1-g) M(g)
    Nr=[N[0]-N1]+list(N[1:])
    for c in Nr[:-1]: acc=acc+c; M.append(acc)
    dm=max(d[-1].b,d[-2].b)
    if 'S' not in CACHE: CACHE['S']=sum(x*y for x,y in zip(d,E))
    S=CACHE['S']+iv.mpf([0,1])*dm*tail
    out=N1*S; e=CACHE.setdefault('e',[d[0]]+[d[n]-d[n-1] for n in range(1,len(d))]); zz=I(z); de=max(abs(e[-1]).b,((1+zz)*dm/(2*NN*(1-zz))).b)
    for j,c in enumerate(M):
        s=CACHE[j] if j in CACHE else CACHE.setdefault(j,sum(e[n]*E[n+j] for n in range(j%2,NN+1-j,2))); dd=max(de,max(abs(x).b for x in e[NN-j-1:])); out+=c*(s+iv.mpf([-1,1])*dd*tail)
    return out
# ---------- 3. the chain of bounds
def chain(t,U0,U1,elow,v,S,ell=Fr(3),th=Fr(4,5),df=Fr(1,1000),extra=0,show=False):
    sq=iv.sqrt; t=I(t); u=I(0)+iv.mpf([I(U0).a,I(U1).b]); J=2*t*t; al,y,eta,r,mt,cP,cG,Tn=[I(B[k]) for k in('alpha','y','eta','r','mt','cP','cG','T')]
    al,y,r,mt,Tn=al*t,y*t,r*t,mt*t,Tn*t; cP=sq(I(6))*cP*t; cG=sq(I(6))*cG*t; tau=4*sq(I(6))*t; df=I(df)
    vv=1/(2*u+3); w=1/(u+2); D=(5+vv-4*w)/4; assert D.b<1 and D.a>0; b=(3-vv)/2; a=((5+vv)/2+2*w)/2; f=3*b*J/4+df*J/2; gap=I(2)
    up=lambda x:I(x.b); D_=D
    dA=3*eta*((1+y*y)**72-1)+18*f*y*y/J
    tau1=6*mt
    def g01(x): e=tau1**2/x; assert (x-e-tau1).a>0; return 1/(x-e),1/(x-e-tau1)-1/(x-e)
    qO=cP/(1-tau*cG/gap); p=up(qO**2+(cG*qO/gap)**2)
    def small(p): q=sq(p); g=cG*q/gap; q2=cP*q+tau*g; return q,g,(al+Tn*sq(I(2))*g)/2+q2,q2
    def err(x,p):
        g0,g1=g01(x); q,g,q1,q2=small(p)
        return 3*eta*(10*(g0+g1)+46*g1)*p+3*b/4*g0*p+3*f/J*p+6*sq(I(2))*q1*Tn*g/J
    th=I(th)
    for _ in range(25):
        g0,g1=g01(th); kB=((g0-1)*(1+3*a/4+3*b/4)+dA+err(th,p)+df)/(1-th); p=up(I(min(p.b,(kB*J).b)))
    q,g,q1,q2=small(p); g0,g1=g01(I(1)); er=up(dA+(g0-1)*(3*a/4+3*b/4)+err(I(1),p)+df); zeta=up((er+g0-1)/(3*g0)/(1-D)); A0=I(((I(elow)-er)/(3*g0)).a)
    L=I(ell); ex=iv.exp; i0=1-ex(-L); kap=4*(1-ex(-2*L)); ps=I(Fr(1,2))+3*y; zz=up(I(max((3*y).b,(q/2+y/2+6*y*q).b)))
    h=6*eta*J+f+33*y*r*(1+sq(I(2))*q)+6*sq(I(2))*r*q+6*al*y*q1+60*sq(I(3))*al*y*q+18*y*f
    eb=sq(I(2))/kap*(2*h*(L-1+ex(-L))+i0*(4*q*zz+4*ps*g)+4*ps*tau*q+2*zz*tau+2*ps*tau*q+2*ps*f+2*ps*tau**2+sq(I(2))/2*(I(Fr(1,2))+6*y)*g)+3*y*q1
    dC=540*al*y*p/J+I(Fr(9,8))*p+df/2+132*y*q1*eta+12*y*q1*f/J+(132*al*y*y*q1+1920*sq(I(3))*al*y*y*q)/J+(6*mt*p+I(Fr(43,10))*r*q1*g)/J+768*r*y*(q2+sq(I(2))*g)/J+4224*y*y*r*q/J+(72*q*f*y+396*f*y*y)/J+I(extra)
    fl=lambda x:float(mp.make_mpf(x._mpi_[0])); c0=I(Fr(int(6000*fl(A0)/(2+fl(D))*(1+fl(D))),1000)); E,d,tail=S; vI=[I(c) for c in v]; v1=sum(vI); nv=sum(abs(c) for c in vI)
    def F(r1,r3):                                     # lower bound of  s0/4 + r1 - integral, linear in r1,r3
        n0=6*(r1+D_*r3)+up(dC)+c0; n1=6*(D_*r1+r3)+c0*I(z); N=[I(0)]*(len(vI)+1)
        for k,c in enumerate(vI): N[k]+=c*n0; N[k+1]+=c*n1
        return r1-expect(N,E,d,tail)/(2*sq(6*kap*c0))
    q4=I(Fr(1,4)); r1=(A0-D_*zeta)/(2+D_); pts=[(r1,r1+zeta),((A0+D_/4)/2,-q4),(q4,q4+zeta),(q4,-q4)]
    low=min(F(*x).a for x in pts)
    at=sq(I(2))/(2*kap)*sq(3/kap)*sq(c0)*2*nv*128*L*i0*i0*t*t
    m1=(I(s0)/4*(1-p)+low-(nv+v1)*eb-at)/v1
    P=2*m1-g; root=fl(sq(I(max(fl(P),0.)))-q)
    if show: print("    p<=%.2e q<=%.2ft kB<=%.2f err<=%.2e zeta<=%.2e ebar<=%.2e dC<=%.3f a-term<=%.1e"%(p.b,(q/t).b,kB.b,er.b,zeta.b,eb.b,dC.b,at.b))
    return fl(m1), (root**2 if root>0 else 0)
if __name__=="__main__":
    import cube_energy as ce
    print("1. norms"); exact_norms(B)
    v=[Fr(x,10000) for x in (3502,10030,1011,-5933,9939,-2088,-7541,4746,-156)]
    w,c2,c1=check_v(v); print("2. v - max(0,s0+gamma) on the grid >= %.2e, loss between grid points <= %.1e, at the corner <= 0 loss"%(w,c2)); 
    if w<c2: v[0]+=Fr(3,10000); w,c2,c1=check_v(v); print("   v0 raised: %.2e against %.1e"%(w,c2))
    assert w>c2
    S=sums(); print("   walk sums up to %d steps, rest %.4f"%(NN,S[2].b))
    Df=lambda u:1+(u*u-2)/(2*(2*u+3)*(u+2))
    def cover(t,umax,n,show=False,df=Fr(1,1000),only=None):
        m=[1,1]
        for i in (range(n) if only is None else [only]):
            a,b=Fr(umax)*i/n,Fr(umax)*(i+1)/n; Dl=Df(a).limit_denominator(1000)-Fr(1,500); e=ce.elow(Dl)      # trial energy grows with D
            x=chain(t,a,b,e,v,S,df=df,show=show and i in(0,n-1)); m=[min(m[0],x[0]),min(m[1],x[1])]
        return m
    print("3. theorem 1: t in units J_b=2, t/J = 3t/8; window of the rung energies in units K"); good=True
    ROWS=[(1600,Fr(0),1,Fr(1,1000),.005),(2000,Fr(1,3),16,Fr(1,1000),.004),(2500,Fr(2,3),40,Fr(1,1000),.013),(3000,Fr(1),90,Fr(1,1000),.013),(10000,Fr(1),60,Fr(1,1000),.034),(10000,Fr(2,3),40,Fr(5,1000),.022),(3000,Fr(0),1,Fr(15,1000),.015),(10000,Fr(0),1,Fr(25,1000),.015)]
    quick='quick' in sys.argv            # only the interval of U next to the upper end
    for tJ,umax,n,df,cl in ROWS:
        m=cover(Fr(8,3*tJ),umax,n,df=df,only=n-1 if quick else None); ok=m[0]>0 and m[1]>=cl; good&=ok
        print("  t <= J/%d, 0 <= U <= %s J, window %s K: m1^2 >= %.5f, P >= %.5f, claimed %s  %s"%(tJ,umax*Fr(3,4),df,m[0],m[1],cl,"PASS" if ok else "FAIL"))
    print("4. controls (must fail)")
    print("  t/J=1/1200:",chain(Fr(1,450),0,0,ce.elow(Fr(83,100)),v,S)[0]>0,"| bare pair operator (+.87 in the double commutator, ESTIMATE from fixed_t_test.py):",chain(Fr(1,10**6),0,0,ce.elow(Fr(83,100)),v,S,extra=Fr(87,100))[0]>0,"| window .3 K:",chain(Fr(1,10**6),0,0,ce.elow(Fr(83,100)),v,S,df=Fr(3,10))[0]>0)
    try: chain(Fr(1,10**6),Fr(3,2),Fr(3,2),Fr(4,5),v,S); print("  D>1 accepted: BAD")
    except AssertionError: print("  D>1 refused")
    print("THEOREM 1 CONFIRMED" if good else "THEOREM 1 NOT CONFIRMED")
