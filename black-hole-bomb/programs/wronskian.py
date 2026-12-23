#!/usr/bin/env python3
"""Program W (ball arithmetic, python-flint): a Wronskian W(omega) whose zeros are the modes with l = m.  M = 1.
Radial equation  D (D R')' + U R = 0,  D=(r-r+)(r-r-),
U = w^2 (r^2+a^2)^2 - 4 a m w r + a^2 m^2 - D (mu^2 r^2 + a^2 w^2 + Lam).
Angular equation: Lam = eigenvalue near m(m+1) of -Laplace-c2 cos^2 on functions exp(i m phi) f, c2=a^2(w^2-mu^2).
Decaying solution: exp(-k r) r^(chi-1) u(r), truncated series in 1/r with a Volterra bound for the rest; carried inwards by Taylor
steps with a majorant for the tail; horizon solution (r-r+)^(-i sigma) times a Frobenius series with a majorant for the tail.
Every ball contains the exact value for all parameters in the input balls."""
from flint import arb, acb, ctx
def up(z):  # upper bound of |z| as exact arb
    return acb(z).abs_upper()
def lo(z):
    return acb(z).abs_lower()
def cball(r):  # complex box containing the disc |z|<=r
    r=arb(r).abs_upper(); return acb(arb(0,r),arb(0,r))
I=acb(0,1)
def angular(c2,m,L=None):
    """eigenvalue near m(m+1) for |c2|<=1 (Riesz: gap to the next one of the same parity >= 10)"""
    C=up(c2); assert C<1
    if L is None: L=m+2*(6+ctx.prec//24)
    def A2(l): return arb(l*l-m*m)/(4*l*l-1)
    Lam=acb(m*(m+1))+cball(C)
    ls=list(range(m,L+1,2)); top=ls[-1]
    diag={l:acb(l*(l+1))-c2*(A2(l)+A2(l+1)) for l in ls}
    e2={l:c2*c2*A2(l+1)*A2(l+2) for l in ls}
    for it in range(60):
        den=arb((top+2)*(top+3))-C-up(Lam)-1; assert den>1
        T=cball(C*C/16/den)     # |T_top| <= |e|^2/(gap-1), induction from infinity
        for l in reversed(ls[:-1]): T=e2[l]/(diag[l+2]-Lam-T)
        new=diag[m]-T
        if not (new.real.rad()+new.imag.rad() < Lam.real.rad()+Lam.imag.rad()): break
        Lam=new
    return Lam
def pmul(p,q):
    r=[acb(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): r[i+j]=r[i+j]+x*y
    return r
def shift(p,s):
    p=list(p); n=len(p)
    for i in range(n-1):
        for j in range(n-2,i-1,-1): p[j]=p[j]+s*p[j+1]
    return p
class Prob:
    def __init__(s,b,mu,w,m,Lam=None):
        s.b,s.mu,s.w,s.m=acb(b),acb(mu),acb(w),m
        s.a2=1-s.b*s.b; s.a=s.a2.sqrt(); s.rp=1+s.b; s.d=2*s.b
        s.k2=s.mu*s.mu-s.w*s.w; s.k=s.k2.sqrt(); assert s.k.real>0
        s.Lam=angular(-s.a2*s.k2,m) if Lam is None else Lam
        s.chi=(2*s.w*s.w-s.mu*s.mu)/s.k
        s.sig=(2*s.rp*s.w-s.a*m)/s.d
        w=s.w; a2=s.a2; am=s.a*m
        # U in powers of r
        q=[a2,acb(0),acb(1)]
        U=[w*w*x for x in pmul(q,q)]; U[1]=U[1]-4*am*w; U[0]=U[0]+am*am
        De=[a2,acb(-2),acb(1)]; v=pmul(De,[a2*w*w+s.Lam,acb(0),s.mu*s.mu])
        s.Ur=[x-y for x,y in zip(U,v)]; s.De=De
        Uy=shift(s.Ur,s.rp); Uy[0]=(2*s.rp*w-am)**2   # exact value at r+
        s.Uy=Uy
    def infinity(s,y0,N):
        r=s.rp+y0; k,chi=s.k,s.chi
        D2=dict(enumerate(pmul(s.De,s.De))); DDp=dict(enumerate(pmul(s.De,[acb(-2),acb(2)])))
        def mul(p,q):
            o={}
            for i,x in p.items():
                for j,y in q.items(): o[i+j]=o.get(i+j,acb(0))+x*y
            return o
        def add(*ps):
            o={}
            for p in ps:
                for i,x in p.items(): o[i]=o.get(i,acb(0))+x
            return o
        h={0:-k,-1:chi-1}; h2=add(mul(h,h),{-2:-(chi-1)})
        A1=add({i:2*x for i,x in mul(h,D2).items()},DDp)
        A0=add(mul(D2,h2),mul(DDp,h),dict(enumerate(s.Ur)))
        A0.pop(4); A0.pop(3)      # vanish identically by the choice of k and chi
        z=acb(0); G=lambda p,i:p.get(i,z)
        c=[acb(1)]; term=lambda p,j:c[j]*(G(D2,p+j+2)*(j*(j+1))-G(A1,p+j+1)*j+G(A0,p+j))
        for n in range(1,N+1):
            t=z
            for j in range(max(0,n-5),n): t=t+term(3-n,j)
            c.append(-t/(2*k*n))
        ri=1/r; u=z; up_=z; far=sum((up(c[n])/lo(r)**n for n in range(1,N+1)),arb(0))
        for n in range(N,-1,-1): u=u*ri+c[n]; up_=up_*ri+(-n)*c[n]
        up_=up_*ri
        r0=lo(r); a2=up(s.a2); assert r0>10
        lowD=1-2/r0-a2/r0**2; C=(1+2/r0+a2/r0**2)/lowD; C2=1/lowD**2
        kap=s.k.real-(chi.real.abs_upper())/r0; assert kap>0
        res=arb(0)
        for n in range(N+1,N+6):
            t=z
            for j in range(max(0,n-5),N+1): t=t+term(3-n,j)
            res=res+up(t)/r0**(n-N-1)
        rho0=C2*res; q0=C2*sum((up(A0[i])*r0**(i-2) for i in A0),arb(0))
        eta=C/(2*kap)*q0/((N+2)*r0); assert eta<1
        Eb=C/(2*kap)*rho0/(N+1)/(1-eta)
        e=Eb/r0**(N+1); ep=C/(2*kap)*(rho0/r0**(N+2)+q0*Eb/r0**(N+3))
        u=u+cball(e); up_=up_+cball(ep); s.far=far+e      # |u-1| <= far for all larger r (real parameters)
        return u, up_+(chi*ri-ri-k)*u
    def step(s,y0,R,Rp,dy,N):
        """Taylor step from y0 to y0+dy (y = r-r+): transition matrix with exact unit data, then applied to the ball"""
        q=shift([acb(0),s.d,acb(1)],acb(y0)); p1=q[1]
        D2=pmul(q,q); DD=pmul(q,[p1,acb(2)]); U=shift(s.Uy,acb(y0)); inv=1/D2[0]
        n=N+1; L0=lo(D2[0]); B=[arb(0)]*7
        for i in range(1,7):
            x=arb(0)
            if i<=4: x=x+up(D2[i])+up(DD[i-1])/(n-1)
            if 0<=i-2<=4: x=x+up(U[i-2])/(n*(n-1))
            B[i]=(x/L0).abs_upper()
        z=arb(lo(acb(y0)).mid())/2
        for _ in range(60):
            if sum((B[i]*z**i for i in range(1,7)),arb(0))<1: break
            z=arb((z*arb(0.9)).mid())
        else: raise ArithmeticError('majorant')
        dy=acb(dy); ad=up(dy); x=ad/z; assert x<1, 'step too long'; sc=acb(ad)
        cfs=[]
        for n in range(2,N+1):
            row=[]; pre=-inv/(n*(n-1))
            for i in range(1,min(n,6)+1):
                j=n-i; cf=acb(0)
                if i<=4: cf=cf+D2[i]*(j*(j-1))+DD[i-1]*j
                if 0<=i-2<=4: cf=cf+U[i-2]
                row.append(cf*pre)
            cfs.append(row)
        # columns for the data (1,0) and (0,1/|dy|), scaled variables (R, |dy| R'); dy may be a ball around an interval
        T=[]
        for h0,h1 in ((acb(1),acb(0)),(acb(0),1/sc)):
            h=[h0,h1]
            for n in range(2,N+1):
                t=acb(0)
                for i,cf in enumerate(cfs[n-2],1): t=t+cf*h[n-i]
                h.append(t)
            G=arb(0)
            for j in range(N-5,N+1): G=G.max(up(h[j])*z**j)
            tail=G*x**(N+1)/(1-x); taild=G/ad*x**(N+1)*((N+1)/(1-x)+x/(1-x)**2)
            S=acb(0); Sp=acb(0)
            for n in range(N,-1,-1): S=S*dy+h[n]
            for n in range(N,0,-1): Sp=Sp*dy+n*h[n]
            T.append((S+cball(tail),Sp+cball(taild)))
        X=sc*Rp
        return T[0][0]*R+T[1][0]*X, T[0][1]*R+T[1][1]*X
    def horizon(s,y1,N):
        d,U,sg=s.d,s.Uy,s.sig; g=[acb(1)]
        for n in range(1,N+1):
            t=acb(0)
            for i in range(1,min(n,4)+1):
                e=n-i-I*sg; cf=U[i]
                if i==1: cf=cf+d*e*(2*e+1)
                if i==2: cf=cf+e*(e+1)
                t=t+cf*g[n-i]
            g.append(-t/(d*d*n*(n-2*I*sg)))
        n=N+1; S=up(sg); dn=lo(d)**2*(1-2*S/n); assert dn>0
        e=1+S/n
        B=[0,(up(d)*(2*e*e+e/n)+up(U[1])/n**2)/dn,(e*e+e/n+up(U[2])/n**2)/dn,up(U[3])/n**2/dn,up(U[4])/n**2/dn]
        z=arb(lo(d).mid())/2
        for _ in range(60):
            if sum((B[i]*z**i for i in range(1,5)),arb(0))<1: break
            z=arb((z*arb(0.9)).mid())
        else: raise ArithmeticError('majorant')
        G=arb(0)
        for j in range(N-3,N+1): G=G.max(up(g[j])*z**j)
        x=up(acb(y1))/z; assert x<1,'y1'
        tail=G*x**(N+1)/(1-x); taild=G/up(acb(y1))*x**(N+1)*((N+1)/(1-x)+x/(1-x)**2)
        S0=acb(0); Sp=acb(0); y=acb(y1)
        for n in range(N,-1,-1): S0=S0*y+g[n]
        for n in range(N,0,-1): Sp=Sp*y+n*g[n]
        S0=S0+cball(tail); Sp=Sp+cball(taild)
        return S0, Sp-I*sg/y*S0
def grid(k0,b0,digits):
    """exact numbers (floats/ints): start y0, series length, steps, match point"""
    from math import ceil,log
    y0=int(ceil((digits*2.45+25)/(2*k0))); Ninf=int(2*k0*y0*0.95)
    y1=float('%.6f'%(0.25*b0)); ys=[float(y0)]
    n=int(ceil(log(y0/y1)/log(1/0.86)))
    q=(y1/y0)**(1.0/n)
    for i in range(1,n): ys.append(y0*q**i)
    ys.append(y1)
    NT=[int(digits*1.25+12+4.5*k0*abs(ys[i+1]-ys[i])) for i in range(len(ys)-1)]
    return dict(ys=ys,Ninf=Ninf,NT=NT,NH=int(digits*2.6)+20)
def W(b,mu,w,m,g):
    P=Prob(b,mu,w,m); ys=g['ys']
    R,Rp=P.infinity(ys[0],g['Ninf'])
    for i in range(len(ys)-1):
        R,Rp=P.step(ys[i],R,Rp,acb(ys[i+1])-acb(ys[i]),g['NT'][i])
    H,Hp=P.horizon(ys[-1],g['NH'])
    return (R*Hp-Rp*H)
def mid(z): return acb(arb(z.real.mid()),arb(z.imag.mid()))
def secant(b,mu,w0,m,g,it=40,tol=1e-30,dw=1e-6):
    x0=acb(w0); x1=x0+acb(dw); f0=mid(W(b,mu,x0,m,g)); f1=mid(W(b,mu,x1,m,g))
    for _ in range(it):
        x2=mid(x1-f1*(x1-x0)/(f1-f0)); x0,f0=x1,f1; x1=x2
        if up(x1-x0)<arb(tol): break
        f1=mid(W(b,mu,x1,m,g))
    return x1
def certify(b,mu,wc,m,g,rho,h,r):
    """exactly one zero of W in |w-wc|<r (Rouche with Cauchy bounds from the disc of radius rho)"""
    rho,h,r=arb(rho),arb(h),arb(r); wc=mid(wc)
    Mx=up(W(b,mu,wc+cball(rho),m,g))
    f0=W(b,mu,wc,m,g); fp=W(b,mu,wc+acb(h),m,g); fm=W(b,mu,wc-acb(h),m,g)
    f1=(fp-fm)/(2*h); L1=lo(f1)-Mx*h**2/rho**3/(1-(h/rho)**2)
    lhs=L1*r; rhs=up(f0)+Mx*(r/rho)**2/(1-r/rho)
    return bool(lhs>rhs), float((rhs/L1).mid()), float(Mx.mid()), float(L1.mid())
def nodeless(b,mu,w,m,g,K=8):
    """True if the decaying solution has no zero on (r+,oo): real problem at w = m Om_H; K pieces per Taylor step, then the horizon series"""
    P=Prob(b,mu,w,m); ys=g['ys']; R,Rp=P.infinity(ys[0],g['Ninf'])
    if not P.far<1: return False
    for i in range(len(ys)-1):
        d=acb(ys[i+1])-acb(ys[i])
        for j in range(K):
            v=P.step(ys[i],R,Rp,d*acb(arb((2*j+1)/(2*K),1/(2*K)+1e-12)),g['NT'][i])[0]
            if not v.real>0: return False
        R,Rp=P.step(ys[i],R,Rp,d,g['NT'][i])
    y=arb(ys[-1]/2,ys[-1]/2*(1+1e-12)); return bool(P.horizon(acb(y),g['NH'])[0].real>0)
