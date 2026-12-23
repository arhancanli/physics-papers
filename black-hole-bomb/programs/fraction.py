#!/usr/bin/env python3
"""Program F: Leaver's continued fraction in complex ball arithmetic on Python integers (no library).
A ball is (x,y,r): centre (x+iy)/2^P, radius r/2^P.  Angular eigenvalue from the power series in cos(theta).
Tail of the radial fraction: half-plane lemma of the paper, its inequality is proved for all n >= N."""
from math import isqrt
P=230; ONE=1<<P
def setP(p):
    global P,ONE; P=p; ONE=1<<p
def fr(s):
    """decimal string -> ball"""
    s=str(s); neg=s.startswith('-'); s=s.lstrip('+-'); e=0
    if 'e' in s: s,x=s.split('e'); e=int(x)
    a,_,f=s.partition('.'); n=int(a+f or '0'); e-=len(f)
    v=(n*10**e<<P,1) if e>=0 else ((n<<P)//10**(-e),1)
    return ((-v[0] if neg else v[0]),0,1)
def cx(re,im): a=fr(re); b=fr(im); return (a[0],b[0],2)
def it(n): return (n*ONE,0,0)
def add(a,b): return (a[0]+b[0],a[1]+b[1],a[2]+b[2])
def sub(a,b): return (a[0]-b[0],a[1]-b[1],a[2]+b[2])
def neg(a): return (-a[0],-a[1],a[2])
def muli(a): return (-a[1],a[0],a[2])
def sc(n,a): return (n*a[0],n*a[1],abs(n)*a[2])
def cab(a): return isqrt(a[0]*a[0]+a[1]*a[1])+1      # upper bound of |centre|
def ab_up(a): return cab(a)+a[2]
def ab_lo(a): return max(0,isqrt(a[0]*a[0]+a[1]*a[1])-a[2])
def mul(a,b):
    x=a[0]*b[0]-a[1]*b[1]; y=a[0]*b[1]+a[1]*b[0]
    r=cab(a)*b[2]+cab(b)*a[2]+a[2]*b[2]
    return (x>>P,y>>P,(r>>P)+3)
def inv(a):
    n=a[0]*a[0]+a[1]*a[1]; m=isqrt(n); l=m-a[2]
    if l<=0: raise ZeroDivisionError('ball contains 0')
    return ((a[0]<<(2*P))//n,-((a[1]<<(2*P))//n),(a[2]<<(2*P))//(m*l)+3)
def div(a,b): return mul(a,inv(b))
def half(a): return (a[0]>>1,a[1]>>1,(a[2]>>1)+2)
def csqrt(a):
    """root with positive real part (centre must have positive real part)"""
    assert a[0]>a[2]
    m=isqrt(a[0]*a[0]+a[1]*a[1]); x=isqrt(((m+a[0])<<P)>>1); y=(a[1]<<P)//(2*x); z=(x,y,0)
    d=sub(mul(z,z),a); e=ab_up(d)          # |z^2-w|<=e for w in the ball; root w' : |z-w'|=|z^2-w|/|z+w'|<=e/Re z
    return (x,y,(e<<P)//x+2)
def show(a,d=30):
    f=lambda v:('-' if v<0 else '')+(lambda q:q[:-d]+'.'+q[-d:])(str(abs(v)*10**d>>P).rjust(d+1,'0'))
    from math import log10
    return f(a[0])+' '+('+' if a[1]>=0 else '')+f(a[1])+'i  +/- 1e%.1f'%(log10(a[2]+1)-P*log10(2))
def angular(c2,m,J=None):
    """lam' = Lam - m(m+1): S=(1-u^2)^(m/2) sum b_j u^(2j); minimal ratio t_j=b_j/b_{j-1}; lam' = -2 t_1"""
    J=J or 10+P//12; C=ab_up(c2); assert C<ONE
    lam=(0,0,C)                              # |lam'|<=|c2| (norm of cos^2 at most one)
    for _ in range(80):
        L=ab_up(lam)
        # for j>=J: |t_{j+1}|<=1/2 gives |t_j|<=C/(2j^2-L)<=1/2
        t=(0,0,C*ONE//(2*J*J*ONE-L)+1); assert 2*t[2]<ONE
        for j in range(J-1,0,-1):
            t=div(c2,sub(sub(it(2*j*(2*j+2*m+1)),lam),sc((2*j+2)*(2*j+1),t)))
        n=sc(-2,t)
        if n[2]>=lam[2]: break
        lam=n
    return lam
def consts(b,mu,w,m):
    a2=sub(it(1),mul(b,b)) if b!=it(1) else it(0); a=csqrt(a2) if b!=it(1) else it(0); q=neg(csqrt(sub(mul(mu,mu),mul(w,w)))); bi=inv(b); qi=inv(q)
    lam=angular(mul(a2,sub(mul(w,w),mul(mu,mu))),m); Lam=add(it(m*(m+1)),lam)
    iw=muli(w); g=sub(w,half(sc(m,a))); ig=muli(mul(g,bi)); w2=mul(w,w); q2=mul(q,q)
    v=sub(w,muli(q)); v2=mul(v,v); v2q=mul(v2,qi)
    c0=sub(sub(it(1),sc(2,iw)),sc(2,ig))
    c1=add(add(it(-4),sc(4,muli(sub(w,muli(mul(q,add(it(1),b))))))),sub(sc(4,ig),sc(2,mul(add(w2,q2),qi))))
    c2=sub(sub(sub(it(3),sc(2,iw)),sc(2,mul(sub(q2,w2),qi))),sc(2,ig))
    c3=sc(2,muli(mul(v,v2q))); c3=add(c3,sc(2,mul(v2,b))); c3=add(c3,mul(q2,a2)); c3=add(c3,sc(2*m,muli(mul(q,a))))
    c3=sub(sub(sub(c3,Lam),it(1)),v2q); c3=add(c3,sc(2,mul(q,b))); c3=add(c3,sc(2,mul(ig,add(v2q,it(1)))))
    c4=add(mul(v2q,v2q),sub(sc(2,mul(iw,v2q)),sc(2,mul(ig,v2q))))
    return c0,c1,c2,c3,c4,Lam
def F(b,mu,w,m,N):
    c0,c1,c2,c3,c4,_=consts(b,mu,w,m)
    al=lambda n:add(it(n*n+n),sc(n+1,c0)); be=lambda n:add(it(2*n-2*n*n),add(sc(n,c1),c3)); ga=lambda n:add(it(n*n-3*n),add(sc(n,c2),c4))
    # eps_n = Num/Den, Num = be_n be_{n+1} - 4 al_n ga_{n+1}, Den = be_n be_{n+1}; proof for all n>=N
    B=add(c1,it(2)); G1=sub(c2,it(1)); G0=add(sub(c2,it(2)),c4); A1=add(c0,it(1)); B1=sub(B,it(4)); B0=add(sub(B,it(2)),c3)
    e3=sc(-4,add(c0,add(c1,c2)))
    e2=sub(add(sc(-2,add(B0,c3)),mul(B,B1)),sc(4,add(add(G0,c0),mul(A1,G1))))
    e1=sub(add(mul(B,B0),mul(c3,B1)),sc(4,add(mul(A1,G0),mul(c0,G1)))); e0=sub(mul(c3,B0),sc(4,mul(c0,G0)))
    r1=ab_up(e2)//N+ab_up(e1)//N**2+ab_up(e0)//N**3+3
    dl=(ab_up(B)//(2*N)+ab_up(c3)//(2*N*N)+2); dl2=(ab_up(B1)//(2*N)+ab_up(B0)//(2*N*N)+2)
    dd=dl+dl2+(dl*dl2>>P)+1; assert 2*dd<ONE
    rest=r1+2*((ab_up(e3)+r1)*dd>>P)+2                # |4 n eps_n - e3| <= rest
    lowRe=e3[0]-e3[2]-rest; hiIm=abs(e3[1])+e3[2]+rest
    assert lowRe>0 and hiIm*hiIm<=16*lowRe*N*ONE, 'N too small'   # (K/4n)^2 <= 4 L/(4n)
    AN=neg(div(mul(al(N-1),ga(N)),mul(be(N-1),be(N))))
    wN=(AN[0],AN[1],AN[2]+ab_up(AN)); rho=div(mul(be(N-1),wN),al(N-1))      # a_N/a_{N-1}
    for n in range(N-1,0,-1): rho=neg(div(ga(n),add(be(n),mul(al(n),rho))))
    return add(be(0),mul(al(0),rho))
def certify(b,mu,wc,m,N,rho,h,r):
    """Rouche with Cauchy bounds; rho,h,r negative powers of ten given as exponents"""
    t=lambda e:(ONE//10**e)
    H=t(h); wc=(wc[0],wc[1],0)                       # H/2^P is the step that is really used
    M=ab_up(F(b,mu,(wc[0],wc[1],t(rho)+1),m,N)); f0=F(b,mu,wc,m,N)
    f1=sub(F(b,mu,add(wc,(H,0,0)),m,N),F(b,mu,sub(wc,(H,0,0)),m,N)); f1=(f1[0]*ONE//(2*H),f1[1]*ONE//(2*H),f1[2]*ONE//(2*H)+3)
    err=M*10**(3*rho-2*h)*2 if 3*rho>=2*h else M*2//10**(2*h-3*rho)+1
    L1=ab_lo(f1)-err
    if L1<=0: return False,float('inf')
    lhs=L1//10**r; rhs=ab_up(f0)+2*M//10**(2*(r-rho))+1
    return lhs>rhs, float(rhs/L1)
def root(b,mu,w0,m,N,w1=None,it_=30,tol=None):
    """secant iteration on centres (not rigorous, start value for certify)"""
    tol=tol or ONE>>(P-60)
    c=lambda z:(z[0],z[1],0)
    x0=c(w0); x1=c(w1) if w1 else (x0[0]+ONE//10**6,x0[1],0); f0=c(F(b,mu,x0,m,N)); f1=c(F(b,mu,x1,m,N))
    for _ in range(it_):
        x2=c(sub(x1,div(mul(f1,sub(x1,x0)),sub(f1,f0)))); x0,f0=x1,f1; x1=x2
        if cab(sub(x1,x0))<tol: break
        f1=c(F(b,mu,x1,m,N))
    return x1
def bof(a): return it(1) if float(a)==0 else csqrt(sub(it(1),mul(fr(a),fr(a))))
def fl(z): return (z[0]/ONE,z[1]/ONE)
