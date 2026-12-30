# certificate_3.py: the condition of Proposition 9.4 a third time, and for all larger S and R without Lemma 9.2: M in intervals up to 2^60 (case S),
# every n up to 40 and then intervals of n up to 2^21 (case R). Beyond these limits every rare cost is at most 2^(a log2 M + C - c M r^(3/2)) with a <= 12r+5 and c M > 10^15.
# Written by another author (an AI agent) from the text of Sections 5 to 9 alone, without knowledge of the other two programs; not a line is taken from them.
# Its first version had lost two costs, because the text then used one name for two of them; the comparison of the numbers exposed this. Ball arithmetic: python-flint, 90 bits.
# In the comments: class C1, C2, C3 = I, II, III of the paper; families A_r, A_r' = IV_r; "T" = T, "D" = hops between the two exits; Lam = Omega, X = X, b = beta.
# usage: python3 -I certificate_3.py [control]
import sys, os, math, itertools
from fractions import Fraction as Fr
from flint import arb, acb, ctx, fmpq, fmpz_poly
# exact geometry: k_y(A)=|A|^-2 #{(a,a'): a-a'=y}; k2 = N_2, and kg = N_j as a polynomial in b (list of fractions c0..c3)
def om_exp(d,case):
    if case=='S': return 0 if sum(map(abs,d))==1 else None
    e=0
    for t in d:
        t=abs(t)
        if t>2: return None
        if t==2: e+=1
    return e
def gen(A,case):
    A=list(A); n=len(A); c={}
    for a in A:
        for b in A:
            y=(a[0]-b[0],a[1]-b[1],a[2]-b[2]); c[y]=c.get(y,0)+1
    k2=Fr(sum(v*v for v in c.values()),n**4)
    kg=[0]*4
    rng=(-1,0,1) if case=='S' else (-2,-1,0,1,2)
    ds=[(d,om_exp(d,case)) for d in itertools.product(rng,repeat=3)]
    ds=[(d,e) for d,e in ds if e is not None]
    for y,v in c.items():
        for d,e in ds:
            w=c.get((y[0]+d[0],y[1]+d[1],y[2]+d[2]))
            if w: kg[e]+=v*w
    return n,k2,[Fr(t,n**4) for t in kg]
def ball_cells(rho,case):
    R=range(-rho,rho+1)
    if case=='S': return [p for p in itertools.product(R,repeat=3) if sum(map(abs,p))<=rho]
    return list(itertools.product(R,repeat=3))
def cube(L):   # side L, case R: products of one-dimensional sums
    k={j:Fr(L-abs(j),L*L) for j in range(-L+1,L)}
    k2=sum(v*v for v in k.values()); c1=sum(v*k.get(j+1,0) for j,v in k.items()); c2=sum(v*k.get(j+2,0) for j,v in k.items())
    a=k2+2*c1; e=2*c2                       # one dimension: a+e*b
    return L**3,k2**3,[a**3,3*a*a*e,3*a*e*e,e**3]
def octa(rho): # case S, exact autocorrelation by one product of integer polynomials (Kronecker packing)
    B=ball_cells(rho,'S'); n=len(B); s=4*rho+3; off=rho
    p=[0]*((2*rho)*(s*s+s+1)+1)
    for a in B: p[(a[0]+off)*s*s+(a[1]+off)*s+a[2]+off]=1
    q=fmpz_poly(p); r=q*q                   # the ball is symmetric, so p(x)p(x) = autocorrelation shifted by 2 off
    c=[int(t) for t in r.coeffs()]; m=len(c)
    k2=sum(t*t for t in c); g=0
    for st in (1,s,s*s): g+=2*sum(c[i]*c[i+st] for i in range(m-st))
    return n,Fr(k2,n**4),[Fr(g,n**4),0,0,0]
def union(rho): # B'(rho), case S
    B=set(ball_cells(rho,'S')); B|={(a+1,b,c) for a,b,c in ball_cells(rho,'S')}
    return gen(B,'S')
# Green functions: (S) quadrature with error bounds up to s = 60 and a two-sided tail; (R) 4000 return probabilities and |(1+2cos p)/3| <= max(exp(-p^2/3), 1/3)
def g0_S(S=60):
    I=acb.integral(lambda z,_:((-z).exp()*z.bessel_i(0))**3,0,S).real
    s=arb(S); pi=arb.pi()
    # e^-s I_0(s) = (1/pi) int_0^2 e^(-su) du/sqrt(u(2-u)); 1/sqrt(1-u/2)=sum a_j u^j, a=1,1/4,3/32,.., all > 0
    rem=arb(2).sqrt()-1-arb(1)/4-arb(3)/32          # sum_{j>=3} a_j, so rest <= rem u^3 on [0,1]
    up=1+1/(8*s)+arb(9)/(128*s**2)+rem*arb(15)/8/s**3+(2*pi*s).sqrt()*2/pi*(-s).exp()
    lo=1-(2*pi*s).sqrt()*2/pi*(-s).exp()
    def tail(c): # int_S^inf (2 pi s)^(-3/2) (1+c/s)^3
        return (2*pi)**(-arb(3)/2)*(2/s.sqrt()+3*c*arb(2)/3*s**(-arb(3)/2)+3*c**2*arb(2)/5*s**(-arb(5)/2)+c**3*arb(2)/7*s**(-arb(7)/2))
    U=tail(s*(up-1)); L=tail(arb(0))*lo**3
    return ((I+L)/2).lower(), ((I+U)/2).upper()
def g0_R(N=4000):
    a,b=1,1; S=arb(2); p3=3                          # T_0=T_1=1; terms j=0,1
    S=arb(1)+arb(1)/27
    for n in range(2,N+1):
        a,b=b,((2*n-1)*b+3*(n-1)*a)//n
        p3*=3
        S+=(arb(b)/arb(p3))**3
    t=(arb(3)/(4*arb.pi()))**(arb(3)/2)*2/arb(N).sqrt()*(1+arb(2)**-200)
    return (S/27).lower(), ((S+t)/27).upper()
ctx.prec=90
def A(x):
    if isinstance(x,Fr): return arb(fmpq(x.numerator,x.denominator))
    return arb(x)
def hull(a,b): return A(a).union(A(b))
def up(x): return x.upper()
def lo(x): return x.lower()
def amax(*v):
    r=v[0]
    for t in v[1:]: r=r.max(t)
    return r
G0={'S':up(g0_S()[1]),'R':up(g0_R()[1])}
def cv(t): return (t[0],A(t[1]),[A(x) for x in t[2]])
SB={r:cv(octa(r)) for r in range(1,29)}; SU={r:cv(union(r)) for r in range(1,5)}
D26=[d for d in itertools.product((-1,0,1),repeat=3) if d!=(0,0,0)]
SETS={}
for c in 'SR':
    SETS[c,'one']=cv(gen([(0,0,0)],c))
    SETS[c,'d']=[(sum(1 for d in D26 if sum(map(abs,d))==j),cv(gen([(0,0,0),tuple([1]*j+[0]*(3-j))],c))) for j in (1,2,3)]
six=[]
E4=[(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
for ch in itertools.product((0,1),repeat=4):
    six.append(cv(gen([(0,0,0),(1,0,0)]+[(c,e[1],e[2]) for c,e in zip(ch,E4)],'S')))
SETS['S','c3']=six; SETS['R','c3']=[cv(cube(2))]
CUB={r:cv(cube(2*r+1)) for r in range(1,120)}
MU=lambda K: max(max(1,i)*max(1,K-1-i) for i in range(K))
class Row:
    def __init__(s,case,Ma,Mb,theta,X,gam,gam1,b=None,l=30,q0=75,etabits=10,scaleG=1,halfq=1,npiece=160):
        s.case=case; s.Ma=arb(Ma); s.Mb=arb(Mb); s.theta=A(theta); s.X=A(X); s.gam=A(gam); s.gam1=A(gam1)
        s.l=l; s.q0=q0; s.eta=arb(2)**(-etabits); s.G=G0[case]*A(scaleG); s.hq=A(halfq); s.np=npiece
        s.nu=6 if case=='S' else 26
        iM=hull(0,up(1/s.Ma)) if Mb>Ma else 1/s.Ma
        if case=='S': s.b=arb(0); s.zp=arb(6); s.zM=arb(6)
        else: s.b=b if isinstance(b,arb) else A(b); s.zp=(3+2*s.b)**3; s.zM=s.zp-iM
        s.D=8*up(s.zM)*s.Mb; s.Lam=arb(2)**l*s.Mb        # upper values; the lower ones of Lam are used in h2
        s.LamLo=arb(2)**l*s.Ma
        # tau: t < tau/M as soon as phi(tau/M) < tau/M; worst at the smallest M
        def phi2(t):
            d=(3*t/2).sqrt(); e0=1+4*t+2*(s.theta+d)*d
            if case=='S': return s.X*e0
            iz=1/s.zM
            return s.X*(125*iz*e0+iz**2*(13+6*s.b)**3)
        t=arb(1)
        for _ in range(80): t=up(phi2(t/s.Ma).sqrt()).mid()
        s.tau=(t*(1+arb(2)**-40)).upper()
        assert phi2(s.tau/s.Ma).sqrt()<s.tau, 'tau'
        s.t=s.tau/s.Ma; s.d=up((3*s.t/2).sqrt())
    def q(s,g):
        a=1-A('2.211')*g; r=arb(0)
        if a>0: r=a*a/4
        c=1-2*g
        if c>0: r=r.max(c*c/(2*(1+arb(2).sqrt())))
        return s.hq*r
    def evaluate(s,z,detail=False):
        """upper bound of A_hop for all zeta in the ball z and all M in [Ma,Mb]"""
        case=s.case; nu=s.nu; Ma=s.Ma; eta=s.eta; G=s.G; az=up(abs(z))
        m2=lo(1-z*z-3*s.t); assert m2>0
        e0=up(1+4*s.t+2*az*s.d); e1=up((1-2*z*z).max(arb(0)))
        def MT(g):
            n,k2,kg=g; K=arb(0); bp=arb(1)
            for c in kg: K+=c*bp; bp*=s.b
            return up((s.X*(up(s.zM)*e0*k2+e1*K)).sqrt())
        T0=MT(SETS[case,'one'])
        qg=lo(s.q((1+eta)*s.gam))
        def P(g,sg):
            T=up(MT(g)+sg*z/g[0]); assert T>0
            return up((-qg*m2*Ma/T).exp())
        def Pw(w): return up((-lo(s.q(w+eta*s.gam))*m2*Ma/up(T0+z)).exp())
        kp2=lo(s.gam*s.gam*m2)
        # main term
        eps=up((2*(T0+z)/m2-1).max(arb(0))/Ma)
        u1=2*s.gam1-1; f=(1+u1)**-2
        C2=(f-1+2*u1)/u1**2; rho=amax(arb(2),abs(3*u1+2*u1**2)*f)
        Pg=Pw(s.gam1)
        integ=arb(0); n=s.np; ra=(s.gam1/s.gam).log()
        ws=[s.gam*(ra*i/n).exp() for i in range(n+1)]
        for i in range(n): integ+=Pw(ws[i+1])*up(ws[i]**-2-ws[i+1]**-2)   # P(w) increasing in w
        a0=(1+eta)**2*(1+eps*(C2+f)+2*(eps*(rho**2*eps+9*Pg)).sqrt())+arb(2)**(-2*s.l)+(Pg/s.gam1**2+integ)/m2
        Amain=G*a0+(eta if case=='R' else 0)
        L2=up(s.Lam**2); h2=up((4*s.LamLo)**-2)
        def ksum(K,k0):   # sum_{k>=k0} v_{k+1}^{2(K-1)} p_k/v_k, p_k/v_k=4 D k^2 4^-k, ratio bound own
            j=K-1; r=((arb(4*j)/(k0+1)+arb(2)/k0).exp()/4); assert r<1
            return (8*s.D*arb(k0+1)**2)**(2*j)*4*s.D*arb(k0)**2*arb(4)**(-k0)/(1-r)
        def bits(p):
            return max(0.0,-float(p.log().mid())/math.log(2)) if p>0 else 0
        def K0(K,p): return math.ceil(bits(p)/2)+s.q0+14*(K-1)
        def L4(K,N,ev,sup,p):
            k0=K0(K,p); mu=MU(K)
            return N*mu/kp2*(K*(8*s.D*arb(k0)**2)**(K-1)*ev+K*K*mu/kp2*sup*ksum(K,k0))
        def L4s(K,N,ends,first,p):
            k0=K0(K,p); mu=MU(K)
            return N*mu*(K*(8*s.D*arb(k0)**2)**(K-1)*first+K*K*mu/kp2*ends*ksum(K,k0))
        def ball(r): # B(r), number of cells and geometry
            if case=='R':
                if r in CUB: return CUB[r]
                n=(2*r+1)**3
            else:
                if r in SB: return SB[r]
                n=(2*r+1)*(2*r*r+2*r+3)//3
            return (n,arb(1)/n,[s.zp/n])
        class once(dict):              # a cost may be written once only (in the first version of this program two costs had been overwritten)
            def __setitem__(s_,k,v):
                assert k not in s_, k
                dict.__setitem__(s_,k,v)
        items=once()
        for net,sg,ev0,sp0 in (('p',1,arb(1),L2),('h',-1,h2,h2)):
            P1=P(SETS[case,'one'],sg); Pd=[(c,P(g,sg)) for c,g in SETS[case,'d']]
            sumd=sum((c*p for c,p in Pd),arb(0)); mxd=Pd[0][1] if case=='S' else amax(*[p for _,p in Pd])
            N1=16 if case=='S' else 54
            items[net,'T']=arb(8*N1)/3*G/kp2*ev0*P1
            items[net,'C1']=L4(2,4*(nu-1),2*G*ev0*sumd,2*(nu-1)*sp0*G,sumd)
            Nc,per=(96,48) if case=='S' else (1360,832)
            items[net,'C2']=L4(2,Nc,2*G*ev0*mxd,per*sp0*G,mxd)
            if case=='S': items[net,'D']=4*G/kp2*ev0*Pd[0][1]
            pc=sum((P(g,sg) for g in SETS[case,'c3']),arb(0))
            items[net,'C3']=L4(3,3*nu*nu,G*ev0*pc,nu*nu*sp0*G,pc)
            if net=='h':
                items[net,'L0']=G/kp2*h2
                items[net,'near']=1/(4*kp2.sqrt()*s.LamLo)
            else: items[net,'s1']=(1+eta)*P1
            nb=lambda r:(2*r+1)**3 if case=='R' else (2*r+1)*(2*r*r+2*r+3)//3
            roots=arb(0); r=1
            while True:
                r+=1
                if r in (30,45,70,110):          # start of the tail: the first value at which it is provable
                    tl=s.tail(r,net,z,m2,e0,e1,qg,kp2,L2,h2)
                    if tl<1 or r==110: break
                g=ball(r-1); p=P(g,sg); br=nb(r)
                pu=P(SU[r-1],sg) if (case=='S' and r-1 in SU) else p
                first=(1+eta)*p if net=='p' else p/(4*kp2.sqrt()*s.LamLo)
                x=(L4(2*r,nu*br*br*r,2*G*ev0*p,br*br*sp0*G,p),
                   L4(2*r+1,nu//2*br*br*(2*r+1),G*ev0*pu,br*br*sp0*G,pu),
                   L4s(r,br,br,first,p))
                if r<=4: items[net,'A%d'%r],items[net,"A%d'"%r],items[net,'S%d'%r]=x
                else: roots+=sum((t.sqrt() for t in x),arb(0))
            items[net,'middle']=roots**2; items[net,'tail']=tl**2; items[net,'R1']=arb(0)*r
        s.nitems=len(items)
        rare=sum((up(v).sqrt() for v in items.values()),arb(0))
        tot=up((up(Amain).sqrt()+rare)**2)
        if detail: return tot,dict(a0=a0,Amain=Amain,rare=rare,m2=m2,T0=T0,eps=eps,Pg=Pg,integ=integ/m2,items=items,kp2=kp2)
        return tot
    def tail(s,R1,net,z,m2,e0,e1,qg,kp2,L2,h2):
        """bound for the sum over r>=R1 of the three square roots.
        Own argument: |B(r-1)|>=(4/3)(r-1)^3>=c0 r^3; M t_A<=(X z'(e0+e1)/|A|)^(1/2); so -log2 P >= beta r^(3/2)=:Bt.
        Take k0=ceil(Bt/2)+75+28r+1 for all three (allowed: k0>=14(K-1)+24, K<=2r+1).
        Every term <= 2^F(r), F(r)=C+6 log2(nb(r))+4 log2(2r+1)+2 log2 K-stuff + (4r+1)Lg(r) - min(Bt, Bt+56r+..), see below."""
        # c0 at r>=R1
        c0=arb(4)/3*(1-arb(1)/R1)**3
        c=(s.X*s.zp*(e0+e1)).sqrt()/c0.sqrt()
        beta=lo(qg*m2*s.Ma/(up(c+up(abs(z))/(c0*arb(R1)**(arb(3)/2)))*arb(2).log()))
        l2=arb(2).log()
        def F(r):
            r=arb(r); Bt=beta*r**(arb(3)/2); lg=lambda x:x.log()/l2
            k=Bt/2+75+28*r+2; Lg=lg(8*s.D*k*k)
            nb=lg((2*r+1)**3); K=lg(2*r+1); mu=2*K
            cost=lg(s.nu*s.G+1)+2*nb+K+mu-lg(kp2)     # N mu/kp2 (N<= nu b_r^2 K, for the start b_r)
            f1=cost+K+2*r*Lg+1-Bt                       # first part: K v^(K-1) * 2G ev * P, ev<=1
            f2=cost+2*K+mu-lg(kp2)+lg(L2)+2*nb+(4*r+1)*Lg+1-2*(Bt/2+75+28*r)  # second part, factor <=2 for the sum over k
            return up(f1.max(f2)+1)
        # F(r)/r decreases for r>=R1: every log2(polynomial)/r decreases (arguments>=e r... checked), and
        # d/dln r[(4+1/r)Lg - beta sqrt r] <= (4+1/r)*3/ln2 - beta sqrt(r)/2 < 0; the same with 2 Lg (first part)
        ok=(beta*arb(R1).sqrt()/2>(4+arb(1)/R1)*3/l2)
        f=F(R1)
        if not ok or not f<-R1*2: return arb(10)**6     # not provable here
        x=f/R1                                          # 2^F(r) <= 2^(x r), x<=-2
        return 3*(arb(2)**(x*R1/2))/(1-arb(2)**(x/2))
def boxes(a,b,n):              # intervals of zeta
    a=A(a); b=A(b); h=(b-a)/n
    return [(a+h*i).union(a+h*(i+1)) for i in range(n)]
def worst(row,n,verbose=False):
    best=None
    for z in boxes(-row.theta-row.d,row.d,n):
        v=row.evaluate(z)
        if best is None or v>best[0]: best=(v,z)
    return best
def f(x,k=6): return float(x.mid()) if not isinstance(x,(int,float)) else x
def report(row,n,name):
    v,z=worst(row,n); tot,dt=row.evaluate(z,True)
    q=up(v/row.X)
    print('%-22s A/X=%.5f %s zeta*=%.4f A_main=%.5f a0=%.5f rare=%.2e m2=%.4f Mt0=%.5f eps=%.6f Pg1=%.3e int=%.3e tau=%.5f d=%.5f 3tau/M=%.6f'%(
        name,float(q),'CERTIFIED' if q<1 else 'FAILS',f(z),f(dt['Amain']),f(dt['a0']),f(dt['rare']),f(dt['m2']),f(dt['T0']),f(dt['eps']),f(dt['Pg']),f(dt['integ']),f(row.tau),f(row.d),f(3*row.t)),flush=True)
    return q,dt

F=Fr; n0=lambda n,odd: F(n-1,2*n) if odd else F(n+1,2*n)
def larger_S(p):
    M,th,X,g,g1=p; bad=0; cnt=0; w=None; a=M
    while a<2**60:
        fac=1.004 if a<1.15*M else 1.02 if a<2*M else 1.2 if a<20*M else 4 if a<10**6 else 2**10
        b=max(a+1,math.ceil(a*fac)); row=Row('S',a,b,th,X,g,g1); nz=60 if a<1.15*M else 24
        v,z=worst(row,nz); q=f(up(v/row.X)); cnt+=1; bad+=not (v<row.X)
        if w is None or q>w[0]: w=(q,a,b)
        a=b
    print('   all M >= %d up to 2^60: %d intervals, failed %d, largest A/X %.5f in M = [%d,%d]'%(M,cnt,bad,w[0],w[1],w[2]),flush=True); return bad==0
def larger_R(p):
    n,odd,th,X,g,g1=p; bad=0; cnt=0; w=None; a=n
    while a<2**21:
        step=1 if a<40 else math.ceil(a*(.1 if a<200 else 1))
        b=a+step
        if step==1: M0=M1=a**3; bb=A(n0(a,odd))
        else: M0=a**3; M1=b**3; bb=A(n0(a,odd)).union(A(n0(b,odd)))
        row=Row('R',M0,M1,th,X,g,g1,b=bb)
        v,z=worst(row,60 if a<n+3 else 24); q=f(up(v/row.X)); cnt+=1; bad+=not (v<row.X)
        if w is None or q>w[0]: w=(q,a,b)
        a=b
    print('   all n >= %d (%s R) up to 2^21: %d values and intervals, failed %d, largest A/X %.5f at n = %d'%(n,'odd' if odd else 'even',cnt,bad,w[0],w[1]),flush=True); return bad==0
def damaged(name,*a,**k):
    try: row=Row(*a,**k); v,z=worst(row,60); q=f(up(v/row.X))
    except AssertionError: q=float('inf')
    print('  %-28s A/X %.4g %s'%(name,q,'refused' if q>=1 else 'ACCEPTED'),flush=True); return q>=1
if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='control':
        T=F(57,100); s=('S',200,200,T,F(32,100),F(1,125),F(1,4)); r=('R',343,343,F(55,100),F(65,1000),F(1,125),F(13,50),F(3,7))
        ok=[damaged('S: exponent halved',*s,halfq=F(1,2)),damaged('S: G_0 5 per cent larger',*s,scaleG=F(105,100)),damaged('S: X = .26',*s[:4],F(26,100),*s[5:]),damaged('S: theta = .7',*s[:3],F(7,10),*s[4:]),
            damaged('S: M = 170',s[0],170,170,*s[3:]),damaged('S: M = 194',s[0],194,194,*s[3:]),damaged('S: X = G_0',*s[:4],F(25273,100000),*s[5:]),damaged('R: exponent halved',*r,halfq=F(1,2)),damaged('R: G_0 20 per cent larger',*r,scaleG=F(6,5)),
            damaged('R: X = .05',*r[:4],F(5,100),*r[5:]),damaged('R: theta = .8',*r[:3],F(4,5),*r[4:]),damaged('R: n = 6 (R = 11)',r[0],216,216,*r[3:7],F(5,12))]
        print('RESULT CONTROLS REFUSED' if all(ok) else 'RESULT BAD: a control was accepted')
    else:
        ok=[]; H=os.path.dirname(os.path.abspath(__file__))
        for x in open(os.path.join(H,'rows.txt')):
            if not x.strip() or x[0]=='#': continue
            c,p,*q=x.split(); p=int(p); th,X,g,g1=map(F,q)
            if c=='S': v,_=report(Row('S',2*p,2*p,th,X,g,g1),300,'S = %d, theta = %g'%(p,float(th))); ok+=[v<1,larger_S((2*p,th,X,g,g1))]
            else: n=(p+1)//2; odd=p%2; v,_=report(Row('R',n**3,n**3,th,X,g,g1,b=n0(n,odd)),300,'R = %d, theta = %g'%(p,float(th))); ok+=[v<1,larger_R((n,odd,th,X,g,g1))]
        print('RESULT PASS' if len(ok)==24 and all(ok) else 'RESULT BAD')
