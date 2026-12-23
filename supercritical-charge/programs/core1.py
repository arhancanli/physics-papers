"""Program 1 core (closed forms, Arb balls through python-flint).
Units hbar=c=m_e=1. V(r) = -zeta/r (r>=R), V(r) = -(zeta/R)(c0+c2 (r/R)^2) (r<R), zeta = Z alpha.
ball: c0=3/2, c2=-1/2 ; shell: c0=1, c2=0.   G' = -k/r G+(1+E-V)F,  F' = k/r F+(1-E+V)G  (k = kappa).
Jets: every function of E is an acb_series in e, E = E0+e, cut at CAP terms."""
from flint import arb, acb, acb_series, ctx
CAP=3; ctx.cap=CAP; ctx.prec=160
AINV=arb("137.035999177","0.0000002"); LAMC=arb("386.15926744","0.0000012")   # 10 sigma boxes (CODATA 2022)
AINV0=arb("137.035999177"); LAMC0=arb("386.15926744")
MODEL={'ball':(arb(3)/2,-arb(1)/2),'shell':(arb(1),arb(0))}
def radius(Z,spec,exact=False):
    """spec=('A',r0): R=r0 (2.5 Z)^(1/3) fm ; ('F',fm): fixed radius in fm ; ('N',x): fixed radius in Compton units"""
    lam=LAMC0 if exact else LAMC
    if spec[0]=='A': return arb(spec[1])*((arb(5)/2*Z).log()/3).exp()/lam
    if spec[0]=='F': return arb(spec[1])/lam
    return arb(spec[1])
def zeta(Z,exact=False): return Z/(AINV0 if exact else AINV)
def J(x,d=0): return acb_series([x,d],CAP)
def nrm(s):
    return sum((acb(s[i]).abs_upper() for i in range(CAP)),arb(0))
def addball(s,b):
    b=arb(0,b.abs_upper()); return s+acb_series([acb(b,b)]*CAP,CAP)
def interior(E,R,z,k,model,N=70,s=None):
    """regular solution (G,F) at r=s R (s=1 default) as jets, normalised g_1=1 (k=-1) or f_1=1 (k=+1)"""
    c0,c2=MODEL[model]; s=arb(1) if s is None else s
    a=E*acb(R)+acb(R)+acb(z*c0); b=-E*acb(R)+acb(R)-acb(z*c0); zc=acb(z*c2)
    zero=acb_series([0],CAP); one=acb_series([1],CAP)
    g=[zero,one if k==-1 else zero]; f=[zero,zero if k==-1 else one]
    if k==-1: f[1]=zero
    for n in range(2,N+1):
        gn=a*f[n-1]; fn=b*g[n-1]
        if n>=3: gn=gn+zc*f[n-3]; fn=fn-zc*g[n-3]
        g.append(gn/acb(n+k)); f.append(fn/acb(n-k))
    G=zero;F=zero;p=arb(1)
    for n in range(N+1):
        G=G+g[n]*acb(p); F=F+f[n]*acb(p); p=p*s
    C=nrm(a)+nrm(b)+2*abs(z*c2); q=C/(N-1); assert q<0.5
    S=max((nrm(g[n])+nrm(f[n]) for n in (N,N-1,N-2)),key=lambda t: float(t.abs_upper()))
    t=3*S*q/(1-q)
    return addball(G,t),addball(F,t)
def frob(E,R,z,k,sign,N=40):
    """Frobenius solution r^{s g}(Y0+Y1 r+...) of the outside equation, Y0=(zeta,k+s g), g=+-i sqrt(zeta^2-k^2)"""
    g0=(z*z-k*k).sqrt(); gm=acb(0,g0*sign)
    G=acb_series([acb(z)],CAP); F=acb_series([acb(k)+gm],CAP); SG,SF=G,F; p=arb(1)
    ep=E+acb(1); em=acb(1)-E
    for n in range(1,N+1):
        m=gm+n; d=acb(n)*(gm*2+n)
        u=ep*F; v=em*G
        G=(u*(m-k)+v*acb(z))/d; F=(v*(m+k)-u*acb(z))/d
        p=p*R; SG=SG+G*acb(p); SF=SF+F*acb(p)
    q=(nrm(ep)+nrm(em))*R*(N+g0+2+z)/(arb(N)**2); assert q<0.5
    t=(nrm(G)+nrm(F))*p*q/(1-q)
    fac=(gm*acb(R.log())).exp()
    return addball(SG,t)*fac,addball(SF,t)*fac
def thG(zz):
    """phase function of Gamma(1+iz), analytic: (lgamma(1+iz)-lgamma(1-iz))/(2i); zz jet"""
    I=acb(0,1); return ((zz*I+acb(1)).lgamma()-((-zz)*I+acb(1)).lgamma())/acb(0,2)
def twophi(E,z,k,uni=None):
    """phase 2 phi of rho=|rho|e^{2 i phi}.  uni=None: direct lgamma.  uni=(M,kmin,kmax,dmax): form uniform down to E=-1:
    theta(y+g)-theta(y-g) by the shift Gamma(1+iz)->Gamma(a+iz), a=M+1, Stirling to order 2, all in t=1/y^2=tau/(zeta p)^2.
    remainder <=0.4 (a^2+u^2)^(-5/2), u=max(0,0.7 zeta/k-g) on the Cauchy circle of radius s0=|E+1|/4>=k^2/(4(2+d)), d<=1.5."""
    g=(z*z-k*k).sqrt(); tau=E*E-acb(1); p=-E; one=acb(1)
    c=thG(J(acb(2*g)))*acb(2)-acb(arb.pi())
    den=(p+one)*(p+one)*acb(z*z)-tau*acb(g*g)+tau*acb(k*k)
    c=c+(tau*acb(2*k*g)/den).atan()
    if uni is None:
        kk=tau.sqrt(); y=p*acb(z)/kk
        return c-(kk*acb(2)).log()*acb(2*g)-thG(y+acb(g))+thG(y-acb(g))
    M,kmin,kmax,dmax=uni; a=arb(M+1); s=a*a+g*g; t=tau/(p*p*acb(z*z)); st=t*acb(s); q1=st+one
    DD=q1*q1-t*acb(4*g*g)
    D=(t*acb(2*g*a)/(t*acb(a*a-g*g)+one)).atan()*acb(a-arb(1)/2)
    X=t*acb(4*g*g)/(q1*q1); S=acb_series([1],CAP); q=S; NN=25
    for n in range(1,NN+1): q=q*X; S=S+q/acb(2*n+1)
    for wt in (arb(1)/10,arb(1)/50,arb(1)/300):          # weighted (submultiplicative) jet norm for the tail
        ne=sum((acb(X[j]).abs_upper()*wt**j for j in range(CAP)),arb(0))
        if ne<0.6: break
    assert ne<0.6
    tl=[(ne**(NN+1)/(1-ne)/wt**j).abs_upper() for j in range(CAP)]
    S=S+acb_series([acb(arb(0,r),arb(0,r)) for r in tl],CAP)
    D=D+S*acb(2*g)/q1+DD.log()*acb(g/2)-acb(2*g)
    for j in range(1,M+1): D=D-(t*acb(2*g*j)/(t*acb(j*j-g*g)+one)).atan()
    U=st-one; V2=t*acb(4*a*a)
    D=D-t*U*acb(g/6)/DD
    A=(t*acb(4*a*a-s)-acb(3))*U*(U*U-V2*acb(3))+V2*acb(3)*(U*U*acb(3)-V2)
    D=D+t*t*A/(DD*DD*DD)*acb(g/180)
    c=c-(p*acb(2*z)).log()*acb(2*g)-D
    u=arb(7)/10*z/kmax-g; u2=u*u if u>0 else arb(0); r0=arb(4)/10/((a*a+u2).sqrt()**5)
    if kmin is not None and kmin>0: s0=kmin*kmin/(4*(2+dmax)); rem=[r0/s0**j for j in range(CAP)]
    else:
        L=4*(2+dmax)/(arb(7)/10*z)**2; e=1+g*g/(a*a); rem=[r0,arb(4)/10*L*e/a**3,arb(4)/10*L*L*e*e/a]
    return c+acb_series([acb(arb(0,r.abs_upper()),arb(0,r.abs_upper())) for r in rem],CAP)
def Phi(E,Z,k,model,spec,uni=None,exact=False):
    """Phi(E,Z): -(u/u*) e^{-2 i phi} = e^{i Phi}; real for real E; resonance: e^{i Phi}=|rho|"""
    z=zeta(Z,exact); R=radius(Z,spec,exact)
    Gi,Fi=interior(E,R,z,k,model)
    Gp,Fp=frob(E,R,z,k,1); Gm,Fm=frob(E,R,z,k,-1)
    u=Gi*Fp-Fi*Gp; us=Gi*Fm-Fi*Gm
    w=-(u/us)*(twophi(E,z,k,uni)*acb(0,-1)).exp()
    return w.log()*acb(0,-1)
def threshold(Z,k,model,spec,exact=False):
    """D(Z)= F_in/G_in - F_out/G_out at r=R, E=-1 (exact Bessel K of imaginary order)"""
    z=zeta(Z,exact); R=radius(Z,spec,exact)
    Gi,Fi=interior(J(acb(-1)),R,z,k,model)
    x=acb((8*z*R).sqrt()); nu=acb(0,2*(z*z-k*k).sqrt())
    K=x.bessel_k(nu); Kp=-(x.bessel_k(nu-1)+x.bessel_k(nu+1))/2
    P=(x*Kp/K/2).real
    return (acb(Fi[0])/acb(Gi[0])).real-(P+k)/z, P, K.real
