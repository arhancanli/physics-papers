# First certification of the constants: ball arithmetic (python-flint, 128 bit), third-order terms as integrals over momenta (Section 12.1 of the paper).
# check_D2 verifies Phi(d) < d, check_D1 verifies F > D_1.  All decisions are made on balls.
from flint import arb, acb, ctx
import sys, resource
ctx.prec=128
pi=arb.pi(); q=16*pi**2
R=lambda s:arb(s)
def Aac(al,s):       # FT of e^{-al y}/y^2 at p=e^s: (4 pi/p) atan(p/al); al=0: 2 pi^2/p
    e=(-s).exp()
    return 2*acb(pi)**2*e if al is None else 4*acb(pi)*e*((s.exp()/acb(al)).atan())
def integ(f,lo,hi): # over p in [lo,hi], variable s=log p, integrand f(s)*p
    # f is analytic for |Im s| < pi/2; outside 1.5 a non-finite value is returned, which forces a subdivision
    def w(s,an):
        return f(s)*s.exp() if bool(abs(s.imag)<R('1.5')) else acb('nan')
    v=acb.integral(w,acb(R(lo).log()),acb(R(hi).log()),rel_tol=arb(2)**-60,abs_tol=arb(2)**-90,eval_limit=2000000)
    return v.real
LO,HI='1e-7','1e9'
def T_up(N,mu,a,M):  # third-order term of D_2, all rates > 0; C -> C_mu, mass M in the outer line
    d2=M*M-mu*mu
    def f(s):
        A=lambda al:Aac(al,s); p2=(2*s).exp()
        F1=(A(2*mu+a)-A(mu+M+a))/acb(q*d2); F0=(A(2*mu)-A(mu+M))/acb(q*d2); G2=A(2*mu)/acb(q); L2=A(2*mu+a)/acb(q)
        return p2/acb(2*pi*pi)*(F1*(G2*G2+2*L2*G2)+(1+R(N)/2)*F0*L2*G2)
    # A_al - A_be <= 4 pi (be-al) min(1/p^2, 1/(al be)), A <= min(2 pi^2/p, 4 pi/al)
    K=(4+R(N)/2)*4*pi*(M-mu)/(q*d2)/q**2/(2*pi*pi)
    small=K/(4*mu*mu)*(4*pi/(2*mu))**2*R(LO)**3/3; big=K*(2*pi*pi)**2/R(HI)
    return R(N+2)/54*(integ(f,LO,HI)+(small+big)*arb(0.5,0.5))
def T_low(N,a1,lam):  # third-order term of D_1 with g1 = Yukawa(a1), C critical, lam = sum v e^{-r y}
    def f(s):
        A=lambda al:Aac(al,s); p2=(2*s).exp(); A0=A(None); La=sum(v*A(r) for v,r in lam); Lb=sum(v*A(r+a1) for v,r in lam)
        return p2/acb(2*pi*pi)*((La-Lb)*(A0*A0+2*La*A0)+(1+R(N)/2)*(A0-A(a1))*La*A0)/acb(q**3*a1*a1)
    # 0 <= La,Lb <= A0 = 2 pi^2/p near 0: integrand <= (4+N/2) p^2 A0^3 /(2 pi^2 q^3 a1^2) ~ 1/p ; better: La <= 4 pi/r_min*2, A0-A(a1) <= A0
    rm=min((r for v,r in lam),key=lambda r:float(r)); Lm=3*4*pi/rm
    small=(Lm*(2*pi*pi)**2*R(LO)+ (2*Lm*Lm*2*pi*pi)*R(LO)**2+(1+R(N)/2)*(2*pi*pi)**2*Lm*R(LO))/(2*pi*pi*q**3*a1*a1)
    diff=sum(abs(v)*4*pi*a1 for v,r in lam)  # |La-Lb| <= diff/p^2, A0-A(a1) <= 4 pi a1/p^2, La <= 3 A0
    big=(diff*7+(1+R(N)/2)*4*pi*a1*3)*(2*pi*pi)**2/R(HI)/(2*pi*pi*q**3*a1*a1)
    return R(N+2)/54*(integ(f,LO,HI)+(small+big)*arb(0,1))
def jconst(cells=12000):
    # upper bound of j by monotone cells in a: (1+asinh(1/a))^4 falls, int_0^a sqrt(1+a^2+b^2) db grows
    inner=lambda a:(a*(1+2*a*a).sqrt()+(1+a*a)*(a/(1+a*a).sqrt()).asinh())/2
    e=R('1e-6'); h=((1/e).log()/cells).exp(); v=e*e*R(3).sqrt()*(1+(1/e).asinh())**4; a=e   # a (1+asinh(1/a))^4 grows on (0,1e-6)
    for i in range(cells):
        z=e*((i+1)*(1/e).log()/cells).exp(); v+=(1+(1/a).asinh())**4*inner(z)*(z-a); a=z
    return 48/pi**4*v
def check_D2(N,mu,a,delta):
    k2=R(N+2)/18; M=lambda d:(mu*mu+k2*((1+a/(3*mu)).log()/q+d/(8*pi*mu))).sqrt()
    B1=1/(8*pi)/(4*pi)/(4*pi*(3*mu+a)); B2=1/(8*pi)*(2/(R(1).exp()*a))/(4*pi*(2*mu+a/2))
    T=T_up(N,mu,a,M(R(0))); Phi=(M(delta)-mu)/(4*pi)+k2*B1+k2*delta*B2+T
    return bool(Phi<delta), mu/(4*pi)+delta, Phi, T
def check_D1(N,a1,a2,b,D,r1,r2,j,cells=24000):
    k2=R(N+2)/18; lam=[(2,b),(-1,2*b)]; t0=a1/a2; X=lambda x:x*x.log()
    main=k2/q/(4*pi*a2)*(a2/a1).log(); loss=t0*k2/(64*pi**3*a1*a1)*sum(v*(X(r+a1)-X(r)-X(a1)) for v,r in lam)
    T=T_low(N,a1,lam); tp=t0/(1-4*pi*D/a1); tm=t0*(1-4*pi*D/a2); dt=(tp-t0).max(t0-tm)
    s0=(1/a2**2).max(tp/a1**2); R1=r1/D; R2=r2/D; y0=R('1e-4'); h=((R1/y0).log()/cells).exp(); I1=R(0); y=y0; lh=h.log()
    g=lambda a,y:(1-(-a*y).exp())/(4*pi*a*a*y)
    c=1/(4*pi)+D*y0; ey=D*y0/2+dt/(8*pi)+b*b*y0*((tp-t0)/(4*pi*a1)+tp*D/a1**2)
    I0=4*pi*y0*(3*D*c*c*(y0/(8*pi)+t0*b*b*y0*y0/(4*pi*a1))+c**3*ey)
    for i in range(cells):       # every factor at its worst end of the cell [y,z]
        z=y*h; Cy=1/(4*pi*y); ga=g(a1,y); l1=(1-(-b*z).exp())**2
        W=(z/(8*pi)).min(1/(4*pi*a1)); BC=(z/(8*pi)).min(1/(4*pi*a2)); bC=(BC+t0*l1*ga).min(t0*ga+g(a2,y))   # b_C = W2-t0 W1-t0(1-lam)g1 = t0 lam g1-g2
        e=D*(2*s0).min(z*z/2)+dt*W+l1*((tp-t0)*ga+tp*D/a1**2)
        I1+=4*pi*z**3*((3*Cy*Cy*D+3*Cy*D*D+D**3)*bC+(Cy+D)**3*e)*lh; y=arb(z.mid()) if i%50 else z
    # drift control: y was rounded to midpoints, the relative error is far below 2^-100 per step
    tail=1/(4*pi)**3/R1*(1/(a1*a2)+1/a2**2)
    P=lambda x:4*pi*(x**3/3+4*x*x/(2*4*pi)+6*x/(4*pi)**2+4*x.log()/(4*pi)**3-1/((4*pi)**4*x))
    I2=D/a2**2*(P(r2)-P(r1)); I3=j/(R('0.99')*R2)/a2**2
    F=main-loss-k2*(tail+(I0+I1)*(1+R('1e-20'))+I2+I3)-T*tp
    return bool(F>D), F, T
conv=128*pi**3/R('1.5').zeta()**(R(4)/3); print('128 pi^3/zeta(3/2)^(4/3) =',conv.str(12)); j=jconst(); print('j =',j.str(10))
P2={1:('0.0367','0.169','0.00205'),2:('0.0426','0.1834','0.00233')}
P1={1:('0.2204','5.78','0.3106','1.58e-5','0.004','0.8777'),2:('0.2695','6.6477','0.3447','1.83e-5','0.004','0.8777')}
ok=True
for N in (1,2):
    a=[R(x) for x in P2[N]]; r=check_D2(N,*a); ok&=r[0]; print('N',N,'upper bound',r[0],' Phi(d) =',r[2].str(8),'< d =',P2[N][2],' third order',r[3].str(8),' D_2 =',r[1].str(8))
    if N==2: print('   c <=',(conv*N*r[1]).str(8))
    b=[R(x) for x in P1[N]]; s=check_D1(N,*b,j); ok&=s[0]; print('N',N,'lower bound',s[0],' F(D_1) >=',s[1].str(8),'> D_1 =',P1[N][3],' third order',s[2].str(8))
    if N==2: print('   c >=',(conv*N*b[3]).str(8))
    bad2=check_D2(N,a[0],a[1],a[2]*R('0.97'))[0]; bb=list(b); bb[3]=b[3]*R('1.03'); bad1=check_D1(N,*bb,j)[0]
    print('   false versions (d lowered, D_1 raised by 3 per cent) must be refused:',bad2,bad1); ok&=not bad1 and not bad2
print('peak MB',round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)); print('RESULT ok' if ok else 'RESULT FAILED')
