# certificate_1.py: the condition of Proposition 9.4 for the twelve rows of rows.txt, for zeta in 60 intervals that cover [-theta-d,d].
# Intervals of decimal numbers (45 digits, outward rounding), geometry in exact rational numbers; standard library only.
# The number printed is an upper bound of A(M_0)/X, where A(M) is the decreasing function of Lemma 9.2: so a value below 1 settles all larger S, or all larger R of the same parity.
# usage: python3 -I certificate_1.py            all rows must pass
#        python3 -I certificate_1.py control    wrong or too bold input: every line must be refused
#        python3 -I certificate_1.py one S 100 57/100 32/100 1/125 25/100
import sys, os, math, itertools, decimal
from fractions import Fraction as Fr
decimal.getcontext().prec=120      # exact signs, absolute values and differences of the 45-digit numbers below
from decimal import Decimal as Dc, Context, ROUND_FLOOR, ROUND_CEILING, ROUND_HALF_EVEN
P=45; DN=Context(prec=P,rounding=ROUND_FLOOR,Emin=-10**8,Emax=10**8); UP=Context(prec=P,rounding=ROUND_CEILING,Emin=-10**8,Emax=10**8)
NE=Context(prec=P+5,rounding=ROUND_HALF_EVEN,Emin=-10**8,Emax=10**8)
class I:
    __slots__=('a','b')
    def __init__(s,a,b=None):
        if isinstance(a,I): s.a,s.b=a.a,a.b; return
        b=a if b is None else b
        s.a=DN.divide(Dc(a.numerator),Dc(a.denominator)) if isinstance(a,(Fr,int)) else a
        s.b=UP.divide(Dc(b.numerator),Dc(b.denominator)) if isinstance(b,(Fr,int)) else b
        assert s.a<=s.b
    def __add__(s,o): o=I(o); return I(DN.add(s.a,o.a),UP.add(s.b,o.b))
    __radd__=__add__
    def __neg__(s): return I(-s.b,-s.a)
    def __sub__(s,o): return s+(-I(o))
    def __rsub__(s,o): return I(o)+(-s)
    def __mul__(s,o):
        o=I(o); L=[(x,y) for x in (s.a,s.b) for y in (o.a,o.b)]
        return I(min(DN.multiply(x,y) for x,y in L),max(UP.multiply(x,y) for x,y in L))
    __rmul__=__mul__
    def inv(s):
        assert s.a>0 or s.b<0; return I(DN.divide(Dc(1),s.b),UP.divide(Dc(1),s.a))
    def __truediv__(s,o): return s*I(o).inv()
    def __rtruediv__(s,o): return I(o)*s.inv()
    def __pow__(s,n):
        r=I(1); x=s if n>=0 else s.inv()
        for _ in range(abs(n)) if abs(n)<8 else (): r=r*x
        if abs(n)>=8:
            e=abs(n)
            while e:
                if e&1: r=r*x
                x=x*x; e>>=1
        return r
def mono(f,x):      # increasing function computed by decimal to P+5 digits (correctly rounded), widened outward
    lo,hi=f(x.a),f(x.b); return I(DN.multiply(lo,Dc(1)-Dc(10)**(-P+2)) if lo>0 else DN.multiply(lo,Dc(1)+Dc(10)**(-P+2)),UP.multiply(hi,Dc(1)+Dc(10)**(-P+2)) if hi>0 else UP.multiply(hi,Dc(1)-Dc(10)**(-P+2)))
exp=lambda x:mono(NE.exp,x); ln=lambda x:mono(NE.ln,x)
def sqrt(x): assert x.a>=0; return mono(NE.sqrt,x)
hull=lambda x,y:I(min(x.a,y.a),max(x.b,y.b))
def pos(x): return I(max(x.a,Dc(0)),max(x.b,Dc(0)))
def imax(x,y): return I(max(x.a,y.a),max(x.b,y.b))
two=I(2); LN2=ln(two); PI=I(Dc('3.14159265358979323846264338327950288419716939'),Dc('3.14159265358979323846264338327950288419716940'))
lt=lambda x,y:x.b<y.a
# ---------- geometry, exact: a set A of cells, N_2(A) = sum k^2 and N_j(A) = sum k k j
add=lambda a,b:(a[0]+b[0],a[1]+b[1],a[2]+b[2])
ALL=[d for d in itertools.product((-1,0,1),repeat=3) if any(d)]
FACE=[d for d in ALL if sum(map(abs,d))==1]
def om(case,d,b):
    if case=='S': return 1 if sum(map(abs,d))==1 else 0
    r=Fr(1)
    for x in d: r*=(1 if abs(x)<=1 else b if abs(x)==2 else 0)
    return r
def kk(case,A,b):
    n=len(A); k={}
    for p in A:
        for q in A: d=(p[0]-q[0],p[1]-q[1],p[2]-q[2]); k[d]=k.get(d,0)+1
    k2=Fr(sum(v*v for v in k.values()),n**4)
    R=[d for d in itertools.product(range(-2,3),repeat=3) if om(case,d,Fr(1))]
    kg=Fr(0)
    for d in R:
        c=sum(v*k.get(add(y,d),0) for y,v in k.items()); kg+=c*om(case,d,b)
    return k2,kg/n**4
def ball(case,r): return [d for d in itertools.product(range(-r,r+1),repeat=3) if case=='R' or sum(map(abs,d))<=r]
def bsize(case,r): return (2*r+1)**3 if case=='R' else (4*r**3+6*r*r+8*r+3)//3
def kbig(r):          # ball |y|_1 <= r, exact: autocorrelation as a product of two long integers
    n=2*r+1; m=4*r+1; W=16; e=lambda x,y,z:((x+r)*m+(y+r))*m+(z+r)     # counts < 2^16
    B=ball('S',r); n1=len(B); assert n1<2**W
    A=sum(1<<(W*e(*p)) for p in B); A2=A*A; k={}     # the ball is symmetric: a-a' and a+a' have the same distribution
    for y in itertools.product(range(-2*r,2*r+1),repeat=3):
        if sum(map(abs,y))<=2*r:
            v=(A2>>(W*(((y[0]+2*r)*m+(y[1]+2*r))*m+(y[2]+2*r))))&(2**W-1)
            if v: k[y]=v
    assert sum(k.values())==n1*n1
    return Fr(sum(v*v for v in k.values()),n1**4),Fr(sum(v*k.get(add(y,d),0) for y,v in k.items() for d in FACE),n1**4)
def kball(case,r,b):
    if case=='S': return kbig(r) if r<=13 else None
    n=2*r+1; k={y:n-abs(y) for y in range(-n,n+1)}; a=[sum(k[y]*k.get(y+e,0) for y in k) for e in (0,1,2)]
    return Fr(a[0]**3,n**12),Fr(a[0]+2*a[1]+2*b*a[2])**3/n**12
def G0(case):       # upper bound of G_0: series of return probabilities p_j, tail p_j <= const (e^-x I_0(x))^3, x = 2j/3
    J=300; s=I(0)
    if case=='S':
        for j in range(J):
            s+=I(Fr(math.comb(2*j,j)*sum(math.comb(j,k)**2*math.comb(2*k,k) for k in range(j+1)),36**j))
        mult=I(2); div=6
    else:
        T=[1,1]
        for j in range(2,J): T.append(((2*j-1)*T[-1]+3*(j-1)*T[-2])//j)
        for j in range(J): s+=I(Fr(T[j],3**j))**3
        mult=I(1); div=27
    x=I(Fr(2*J,3)); brk=1+1/(8*x)+3/(32*x*x)+(exp(-x/2)+exp(-I(J)*ln(I(3))))*sqrt(2*PI*x)   # relative to (2 pi x)^(-1/2), decreasing in x
    s+=mult*brk**3*sqrt(I(3)/(4*PI))**3*2/sqrt(I(Fr(2*J-1,2)))
    return I(s.b)/div
def q(g):           # the function q of Lemma 4.2
    a=pos(1-I(Fr(2211,1000))*g)**2/4; b=pos(1-2*g)**2/(2*(1+sqrt(two))); return imax(a,b)
def kappa_check():  # e^(2.211u)(1-2u+4u^2/3) at its local minimum, the larger root of the derivative
    k=I(Fr(2211,1000)); A=k*Fr(4,3); B=2*k-Fr(8,3); C=k-2; u=(B+sqrt(B*B-4*A*C))/(2*A)
    return exp(k*u)*(1-2*u+Fr(4,3)*u*u)
def evaluate(row,ctl=None):
    case,p=row[0],int(row[1]); th,X,gam,g1=map(Fr,row[2:6]); l,q0,nb=30,75,60
    if case=='S': M=2*p; bl=bh=Fr(0); nu=6
    else:
        n0=(p+1)//2; M=n0**3; nu=26; bl,bh=(Fr(n0-1,2*n0),Fr(1,2)) if p%2 else (Fr(1,2),Fr(n0+1,2*n0))
    zMh=I(6) if case=='S' else I((3+2*bh)**3); zMl=I(6) if case=='S' else I((3+2*bl)**3-Fr(1,M))
    eta=Fr(1,1024); Lam=Fr(2**l*M); g=G0(case); IX=I(X)
    if ctl=='G0': g=g*Fr(115,100)
    assert kappa_check().a>1 and Fr(1,8)<=g1<Fr(1,2) and gam<g1 and q0>=24
    # --- tau: decimal search, then a rigorous check phi(tau/M) < tau/M
    def phi(tau):
        d=sqrt(I(3)*tau/(2*M)); e0=1+4*tau/M+2*(I(th)+d)*d
        return sqrt(IX*e0) if case=='S' else sqrt(IX*(125*e0/zMl+I((13+6*bh)**3)/(zMl*zMl)))
    t=Dc(1)
    for _ in range(80): t=(phi(I(t)).b*2+t)/3
    tau=I(UP.quantize(t*Dc('1.0001'),Dc('0.0001'))); assert lt(phi(tau),tau)
    d=sqrt(3*tau/(2*M)); dh=d.b
    assert lt(sqrt(1+2*I(dh)*th/(1-I(th)**2))/Fr(4,5),IX*zMl) and lt(I(Fr(5,4))/zMl,IX)
    # --- sets
    b=bh; S1=kk(case,[(0,0,0)],b); pr={x:kk(case,[(0,0,0),x],b) for x in ((0,0,1),(0,1,1),(1,1,1))}
    dirs=FACE if case=='S' else ALL
    if case=='S':
        C3=[kk('S',[(0,0,0),(1,0,0)]+[(c>>j&1,)+e for j,e in enumerate(((1,0),(-1,0),(0,1),(0,-1)))],b) for c in range(16)]; nC3=6
    else: C3=[kk('R',list(itertools.product((0,1),repeat=3)),b)]; nC3=8
    BL={r:kball(case,r,b) for r in range(1,29)}
    BU={}                          # two neighbouring balls of radius r-1 (case S, r <= 5)
    if case=='S':
        for r in range(2,6):
            U=sorted(set(ball('S',r-1))|{add(p,(1,0,0)) for p in ball('S',r-1)}); BU[r]=kk('S',U,b)+(len(U),)
    D=8*zMh*M; mu=lambda K:max(max(1,i)*max(1,K-1-i) for i in range(K)); N1=16 if case=='S' else 54
    worst=None; lo,hi=-I(th)-I(dh),I(dh); w=(I(hi.b)-I(lo.a))/nb
    for i in range(nb):
        ze=I((I(lo.a)+w*i).a,(I(lo.a)+w*(i+1)).b); az=I(max(abs(ze.a),abs(ze.b))); az2=az*az
        sq=I(0) if ze.a<=0<=ze.b else I(min(abs(ze.a),abs(ze.b)))**2
        m2=I((1-az2-3*tau/M).a); assert m2.a>0
        e0=1+4*tau/M+2*az*d; e1=pos(1-2*I(sq.a))
        Mt=lambda k:sqrt(IX*(zMh*e0*I(k[0])+e1*I(k[1])))
        def expo(k,n,s,gg):          # exponent (nats), lower bound: sign s = +1 particle, -1 hole
            z=I((ze if s>0 else -ze).b)
            r=q(I(gg))*m2*M/(Mt(k)+z/n)
            return I(r.a)/2 if ctl=='q' else I(r.a)
        gr=(1+eta)*gam
        Pr=lambda k,n,s:exp(-expo(k,n,s,gr))
        Pw=lambda x:exp(-expo(S1,1,1,x+eta*gam))
        # class (0)
        eps=(2*(Mt(S1)+I(ze.b))/m2-1)/M; u=2*g1-1
        C2=((1+u)**-2-1+2*u)/u**2; rho=max(Fr(2),abs((3*u+2*u*u)/(1+u)**2)); Pg=Pw(g1)
        nl=120; ws=[gam+(g1-gam)*Fr(j,nl) for j in range(nl+1)]; I2=I(0)
        for j in range(nl): I2+=Pw(ws[j+1])*(ws[j]**-2-ws[j+1]**-2)
        eps=I(eps.b)
        a0=(1+eta)**2*(1+eps*(C2+(1+u)**-2)+2*sqrt(eps*(rho**2*eps+9*Pg)))+Fr(1,4**l)+(Pg/g1**2+I2)/m2
        Am=g*a0+(eta if case=='R' else 0)
        ikp2=1/(m2*gam**2); ikp=sqrt(ikp2); C2h=I(1)/(16*Lam*Lam); assert lt(I(1),Lam*eta/ikp) and Fr(2**l)>g1
        parts={}
        def k0(ev,K):
            Bt=-ln(I(ev.b))/LN2; assert lt(I(5*K+10),Bt),('Bt',Bt.a,K); return int(Bt.a/2)+1+q0+14*(K-1)
        def chain(name,K,N,evP,supS,s):   # Lemma 7.2; evP: probability of the event, supS: number of indices per pair of cells; k+1 for k_0 as in Lemma 9.2
            kz=k0(evP,K); v=lambda k:8*D*(k+1)*(k+1); fac=I(1) if s>0 else C2h; sup=I(Lam*Lam) if s>0 else C2h
            tail=2*v(kz+1)**(2*(K-1))*4*D*(kz+1)*(kz+1)*exp(I(-2*kz+2)*LN2)
            parts[name]=N*mu(K)*ikp2*g*(K*v(kz)**(K-1)*fac*evP+ikp2*K*K*mu(K)*sup*supS*tail)
        def start(name,K,P0,s):           # Lemma 7.3
            br=bsize(case,K); kz=k0(P0,K); v=lambda k:8*D*(k+1)*(k+1)
            fst=(1+I(eta)) if s>0 else ikp/(4*Lam)
            tail=2*v(kz+1)**(2*(K-1))*4*D*(kz+1)*(kz+1)*exp(I(-2*kz+2)*LN2)
            parts[name]=br*mu(K)*(K*v(kz)**(K-1)*fst*P0+ikp2*K*K*mu(K)*br*tail)
        for s,nm in ((1,'p'),(-1,'h')):
            fac=I(1) if s>0 else C2h
            P1=Pr(S1,1,s); PF,PE,PC=(Pr(pr[x],2,s) for x in ((0,0,1),(0,1,1),(1,1,1)))
            parts[nm+'T']=Fr(8*N1,3)*g*ikp2*P1*fac
            chain(nm+'C1',2,4*(nu-1),2*(6*PF+12*PE+8*PC),2*(nu-1),s)
            pm=PF if case=='S' else imax(PF,imax(PE,PC))
            chain(nm+'C2',2,96 if case=='S' else 1360,2*pm,48 if case=='S' else 832,s)
            if case=='S': parts[nm+'D']=4*g*ikp2*PF*fac
            chain(nm+'C3',3,3*nu*nu,sum((Pr(k,nC3,s) for k in C3),I(0)),nu*nu,s)
            for r in range(2,30):
                nA=bsize(case,r-1); k=BL[r-1] or (Fr(1,nA),6*Fr(1,nA)); PB=Pr(k,nA,s); br=bsize(case,r)
                PU=Pr(BU[r],BU[r][2],s) if r in BU else PB
                chain(nm+'r%d'%r,2*r,Fr(nu,2)*br*br*(2*r),2*PB,br*br,s); chain(nm+'u%d'%r,2*r+1,Fr(nu,2)*br*br*(2*r+1),PU,br*br,s); start(nm+'s%d'%r,r,PB,s)
            # all r >= 30, Lemma 9.3
            den=sqrt(IX*zMh*(e0+e1))+az/sqrt(I(Fr(12,10)*30**3))
            Bt=(q(I(gr))*m2*M*sqrt(I(Fr(12,10)))/(LN2*den))*sqrt(I(30**3)); assert lt(I(35*30),Bt)
            U0=pos(ln(I(nu)*ikp2*g*(1+ikp2)*(1+Lam*Lam)*(1+ikp))/LN2)
            Lg=ln(8*D*(I(Bt.b)/2+q0+842)**2)/LN2; assert Lg.a>28
            U=U0+19*ln(I(61))/LN2+121*Lg-56*30-I(Bt.a); assert U.b<=-120,('U30',U.b)
        parts['ps1']=(1+I(eta))*Pr(S1,1,1); parts['hL0']=g*ikp2*C2h; parts['hs']=ikp/(4*Lam); parts['tail']=I(Fr(1,2**100))
        s=sum((sqrt(I(x.b)) for x in parts.values()),I(0)); tot=(sqrt(I(Am.b))+s)**2; rat=tot/IX
        if worst is None or rat.b>worst[0]: worst=(rat.b,float(ze.a),float(Am.b),float(s.b),float(a0.b),float(eps.b),sorted(((round(float(NE.ln(x.b)/Dc(2).ln()),1),n) for n,x in parts.items()),reverse=True)[:3])
    return worst[0],tau.b,dh,3*tau.b/M,worst[2],worst[3],g.b
def rows(): return [x.split() for x in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'rows.txt')) if x.strip() and x[0]!='#']
def show(row,ctl=None):
    try: v=evaluate(row,ctl)
    except AssertionError as e: print(' '.join(row),ctl or '','| a condition is violated:',str(e)[:60] or 'inequality',flush=True); return False
    print(' '.join(row),ctl or '','| A/X <= %.5f | tau <= %s, d <= %.5f, 3 tau/M <= %.6f | main term %.5f, roots of all rare costs %.1e, G_0 <= %.7f'%((v[0],v[1])+tuple(map(float,v[2:]))),flush=True); return v[0]<1
if __name__=='__main__':
    mode=sys.argv[1] if len(sys.argv)>1 else ''
    if mode=='one': sys.exit(0 if show(sys.argv[2:8]) else 1)
    if mode=='control':
        R=rows(); s0,r13,r14=R[0],R[4],R[5]
        C=[(s0,'q'),(s0,'G0'),(['S','85']+s0[2:],None),(s0[:3]+['25/100']+s0[4:],None),(s0[:2]+['7/10']+s0[3:],None),(r13,'q'),(r14,'G0'),(['R','11']+r13[2:],None),(r14[:2]+['7/10']+r14[3:],None)]
        print('controls: q = exponent of the tail bound halved, G0 = Green function 15 per cent larger, others: M, X or theta outside the proved range'); bad=[c for c in C if show(*c)]
        print('RESULT CONTROLS REFUSED' if not bad else 'RESULT BAD: a control was accepted')
    else:
        ok=[show(r) for r in rows()]; print('RESULT PASS' if all(ok) and len(ok)==12 else 'RESULT BAD')
