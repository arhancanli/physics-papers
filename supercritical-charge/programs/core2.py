"""Program 1, jets in a direction of the (E,Z) plane: E=E0+a e, Z=Z0+b e as acb_series in e (3 terms).
Same formulas as core1 (Frobenius + connection formula), phase of Gamma in the form uniform down to E=-1."""
from flint import arb, acb, acb_series, ctx
from core1 import AINV,LAMC,AINV0,LAMC0,MODEL
CAP=3; ctx.cap=CAP
def J(x,d=0): return acb_series([x,d],CAP)
def nrm(s): return sum((acb(s[i]).abs_upper() for i in range(CAP)),arb(0))
def pm(rs):
    v=[]
    for r in rs: q=arb(0,arb(r).abs_upper()); v.append(acb(q,q))
    return acb_series(v,CAP)
one=acb_series([1],3); zero=acb_series([0],3); I=acb(0,1)
def setup(Z,spec,exact):
    z=Z/acb(AINV0 if exact else AINV); lam=LAMC0 if exact else LAMC
    if spec[0]=='A': R=((Z*acb(arb(5)/2)).log()/acb(3)).exp()*acb(arb(spec[1])/lam)
    elif spec[0]=='F': R=J(acb(arb(spec[1])/lam))
    else: R=J(acb(arb(spec[1])))
    return z,R
def interior(E,R,z,k,model,N=44):
    c0,c2=(acb(x) for x in MODEL[model]); a=R+E*R+z*c0; b=R-E*R-z*c0; zc=z*c2
    g=[zero,one if k==-1 else zero]; f=[zero,zero if k==-1 else one]
    for n in range(2,N+1):
        gn=a*f[n-1]; fn=b*g[n-1]
        if n>=3: gn=gn+zc*f[n-3]; fn=fn-zc*g[n-3]
        g.append(gn/acb(n+k)); f.append(fn/acb(n-k))
    C=nrm(a)+nrm(b)+2*nrm(zc); q=C/(N-1); assert q<0.5
    S=sum((nrm(g[n])+nrm(f[n]) for n in (N,N-1,N-2)),arb(0)); t=3*S*q/(1-q)
    return sum(g,zero)+pm([t]*3),sum(f,zero)+pm([t]*3)
def frob(E,R,z,g,k,sign,N=20):
    gm=g*acb(0,sign); G=z; F=gm+acb(k); SG,SF=G,F; ep=(E+one)*R; em=(one-E)*R
    for n in range(1,N+1):
        m=gm+acb(n); d=(gm*acb(2)+acb(n))*acb(n); u=ep*F; v=em*G
        G=(u*(m-acb(k))+v*z)/d; F=(v*(m+acb(k))-u*z)/d; SG=SG+G; SF=SF+F
    assert nrm(g)<2
    q=(nrm(ep)+nrm(em))*(N+nrm(g)+2+nrm(z))/arb(N-1)**2; assert q<0.5
    t=(nrm(G)+nrm(F))*q/(1-q); fac=(gm*R.log()).exp()
    return (SG+pm([t]*3))*fac,(SF+pm([t]*3))*fac
def wlow2(a,im,v):
    """lower bound of |w|^2 if Re w=a+-t with |t|<=im and |Im w|>=v (the test p1_stirling_test.py calls this function)"""
    lo=a-im; return (lo*lo if lo>0 else arb(0))+v**2
def twophi(E,z,g,k,M,kmin,kmax,dmax):
    """shift Gamma(1+iz)->Gamma(a+iz), a=M+1; Stirling to order 2; all in t=1/y^2; kmin=None: E-box reaches -1"""
    gg=g*g; tau=E*E-one; p=-E; a=arb(M+1); A2=acb(a*a); s=gg+A2; t=tau/(p*p*z*z); st=t*s; q1=st+one
    tg=g*acb(2)
    c=((tg*I+one).lgamma()-((-tg)*I+one).lgamma())/I-acb(arb.pi())       # 2 theta(2g)-pi
    c=c+(tau*g*acb(2*k)/((p+one)*(p+one)*z*z-tau*gg+tau*acb(k*k))).atan()
    DD=q1*q1-t*gg*acb(4)
    D=(t*g*acb(2*a)/(t*(A2-gg)+one)).atan()*acb(a-arb(1)/2)
    X=t*gg*acb(4)/(q1*q1); S=one; q=one; NN=16
    for n in range(1,NN+1): q=q*X; S=S+q/acb(2*n+1)
    for wt in (arb(1)/10,arb(1)/50,arb(1)/300,arb(1)/2000):
        ne=sum((acb(X[j]).abs_upper()*wt**j for j in range(CAP)),arb(0))
        if ne<0.5: break
    assert ne<0.5
    S=S+pm([ne**(NN+1)/(1-ne)/wt**j for j in range(CAP)])
    D=D+S*tg/q1+DD.log()*g/acb(2)-tg
    for j in range(1,M+1): D=D-(t*g*acb(2*j)/(t*(acb(j*j)-gg)+one)).atan()
    U=st-one; V2=t*A2*acb(4); D=D-t*U*g/DD/acb(6)
    B=(t*(A2*acb(4)-s)-acb(3))*U*(U*U-V2*acb(3))+V2*acb(3)*(U*U*acb(3)-V2)
    D=D+t*t*B/(DD*DD*DD)*g/acb(180)
    c=c-(p*z*acb(2)).log()*tg-D
    # Stirling remainder R(w)=ln Gamma(w)-((w-1/2)ln w-w+ln(2 pi)/2+1/(12w)-1/(360w^3)), w=a+-i(y+-g), a>=1>g>0.
    # Points used: p=1+s, |Im s|<=Re s/7, Re s<=1.6 => |arg y|<=0.11 => |ph w|<=pi/2+0.11; circle |w'-w|=|w|/5: |ph w'|<=pi/2+0.312,
    # |w'|>=0.8|w|. DLMF 5.11(ii): |R(w')|<=sec^6(ph/2)/(1260|w'|^5)<=0.0191/|w'|^5<=0.0583/|w|^5. Cauchy: j-th Taylor coefficient
    # <=0.0583*5^j/|w|^(5+j) (0.122 is used below); chain rule with the jets y1,y2,g1,g2 of the direction.
    # |w|^2>=max(0,a-|Im y|)^2+min|Re y+-g|^2; the maximum with 0 matters when the ball for Im y is wider than a.
    z0=arb(acb(z[0]).abs_lower()); zu=arb(acb(z[0]).abs_upper()); g0=arb(acb(g[0]).abs_upper())
    g1=arb(acb(g[1]).abs_upper()); g2=arb(acb(g[2]).abs_upper()); al=arb(acb(z[1]).abs_upper()); eb=arb(acb(E[1]).abs_upper())
    if kmin is not None:
        y=p*z/tau.sqrt(); y1=arb(acb(y[1]).abs_upper()); y2=arb(acb(y[2]).abs_upper()); Y=acb(y[0]).real; gb=acb(g[0]).real
        W=None
        for v in (Y+gb,Y-gb):
            w2=wlow2(a,arb(acb(y[0]).imag.abs_upper()),arb(v.abs_lower())); W=w2 if W is None else W.min(w2)
        W=W.sqrt()
    else:   # E-box reaches -1: k'=|k| in (0,kmax]; every term below increases with k, so k=kmax; |w|>=0.85 zeta/k-g
        kk=kmax; h0=arb("1.2")*(1+dmax)/kk; h1=arb("1.4")/kk**3; h2=arb("2.2")*(1+dmax)/kk**5
        y1=zu*h1*eb+al*h0; y2=zu*h2*eb*eb+al*h1*eb; W=arb(85)/100*z0/kk-g0; assert W>1
    B=arb(122)/1000; rem=[2*B/W**5,10*B/W**6*(y1+g1),10*B/W**6*(y2+g2)+50*B/W**7*(y1+g1)**2]
    return c+pm(rem)
def Phi(E,Z,k,model,spec,M,kmin,kmax,dmax,exact=False):
    z,R=setup(Z,spec,exact); g=(z*z-acb(k*k)).sqrt()
    Gi,Fi=interior(E,R,z,k,model); Gp,Fp=frob(E,R,z,g,k,1); Gm,Fm=frob(E,R,z,g,k,-1)
    w=-(Gi*Fp-Fi*Gp)/(Gi*Fm-Fi*Gm)*(twophi(E,z,g,k,M,kmin,kmax,dmax)*(-I)).exp()
    return w.log()*(-I)
