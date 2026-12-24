"""Constants of the proof in ball arithmetic (Arb). All printed bounds are upper bounds.
python bounds.py S theta1,theta2,...        sup |D| over all real nu, all x>0 and |omega-omega0| <= 1e-5
python bounds.py C theta invh A S0          scalar constants, bound of the trapezoidal rule in alpha (S0 = bound of part S for theta)
python bounds.py E from to ncol NR SU SV      columns from..to-1 of ncol of the ellipse in the orbit amplitude a (half width of the strip in u: 0.13, |alpha| <= 64)"""
import sys
from flint import arb, acb, ctx
ctx.prec=90
pi=arb.pi(); g=arb(7); q=arb(6); I=acb(0,1)
def B(lo,hi): lo=arb(lo);hi=arb(hi); return arb((lo+hi).mid()/2, ((hi-lo)/2).upper()+arb('1e-25'))
r=arb('1e-5'); om0=acb(arb('0.878886'),arb('0.127205')); OM=acb(om0.real+arb(0,r.upper()),om0.imag+arb(0,r.upper()))
def up(x): return arb(x.upper())
def show(x): return '%.8e'%(float(up(x))*(1+1e-8)+1e-300)      # decimal upper bound of a nonnegative ball
def Sstar(th,n=60000):
    """nu -> 1/(nu-z) runs through the circle with centre i/(2 Im z) and radius 1/(2 Im z), z = omega x e^{i theta}: |D| <= |H|(|7+ip/(2 Im z)|+|p|/(2 Im z)), p = 7z-c, c = 12+8/(1+x^4)"""
    th=arb(th); best=arb(0); e=(I*th).exp(); lo,hi=arb(-3),arb(12)
    for k in range(n):
        t=B(lo+(hi-lo)*k/n,lo+(hi-lo)*(k+1)/n); x=e*t.exp(); x4=x**4; H=1/(1+1/x4); c=12+8/(1+x4); z=OM*x; iz=z.imag; assert iz>0
        p_over=(7*z-c)/iz; v=up(abs(H)*(abs(7+I*p_over/2)+abs(p_over)/2)); best=max(best,v,key=lambda s:float(s))
    X=arb(-3).exp(); s=(OM*e).imag; sinT=s/abs(OM); assert 7/sinT<60
    small=X**4/(1-X**4)*(7/sinT+(20/(1-X**4))/(X*s)); X=arb(12).exp(); large=(1/(1-X**-4))*(7/sinT+20/(X*s)*2)
    return max([best,up(small),up(large)],key=lambda s:float(s)), sinT
def K(al,tau=0):
    a=acb(al,tau); return (acb(5)/4+I*a/2).gamma()*(acb(5)/4-I*a/2).gamma()/((acb(7)/4+I*a/2).gamma()*(acb(7)/4-I*a/2).gamma())/2
def J(p): p=arb(p); return (g/2)**((p+1)/2)*((q-p)/2).gamma()/((q+1)/2).gamma()
part=sys.argv[1]
if part=='S':
    for th in sys.argv[2].split(','):
        s,sn=Sstar(th); print('SUP theta',th,'S <=',show(s),flush=True)
if part=='C':
    ths,ih,A,S0=sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),arb(sys.argv[5]); th=arb(ths); sinT=(OM*(I*th).exp()).imag/abs(OM); sl=arb(sinT.lower())
    c0=1/((g/2).exp()*(2*pi/g).sqrt()/2*(2/g)**((q+1)/2)*((q+1)/2).gamma()); print('CONST theta',ths,'invh',ih,'A',A,'S0',sys.argv[5]); print('CONST 2piC0 <=',show(2*pi*c0),' K0 <=',show(K(0).real),' KA <=',show(K(A).real))
    a=arb('2.1'); x=2*a; sh=x.sinh()/x; w1=sh.log()+x.cosh()/sh-1; tl=2*pi*c0/2*(-g*w1/2).exp()*arb('1.01')*(w1/2).sqrt()*(2/g)*(1+1/(g*w1)); print('CONST amass <=',show(tl))
    d=arb('.49'); h=arb(1)/ih; aw=abs(OM); eps=1/((2*pi*d/h).exp()-1)
    def side(tau,s):
        J1=J(-1-2*tau)
        if s<=0: return up(abs(K(0,abs(tau)))*J1*(S0+20/(aw*sl))) if s<0 else up(abs(K(0,abs(tau)))*J1*S0)
        c2=2**s*S0+2*g*arb(2)**(s-1); c1=arb(2)*20/aw*arb('1.05'); best=arb(0)
        for k in range(4000):
            a0=arb(k)/10; a1=arb(k+1)/10; m2=((arb('.5')+tau)**2+a1**2)*J(-3-2*tau)/g+4*J(-5-2*tau)
            v=up(abs(K(a0,abs(tau)))*(c1*J1+c2*aw**(-s)*m2**(s/2)*J1**(1-s/2))); best=max(best,v,key=float)
        m2c=J(-3-2*tau)/g+(1+4*J(-5-2*tau))/arb(400)**2; v=up(abs(K(400,abs(tau)))*400*arb('1.01')*(c1*J1/400+c2*aw**(-s)*m2c**(s/2)*J1**(1-s/2))); return max(best,v,key=float)
    N={}
    for sg in (d,-d):
        for tau in (d,-d): N[(float(sg),float(tau))]=(side(-sg,sg-tau)*side(tau,sg-tau)).sqrt()
        N[(float(sg),0.)]=(side(-sg,sg)*side(arb(0),sg)).sqrt()
    mx=max([v for k_,v in N.items() if k_[1]!=0.],key=float); Del=2*eps*mx; EE=(N[(float(d),0.)]**2+N[(float(-d),0.)]**2).sqrt()*arb('1.0001')
    print('CONST Nmax <=',show(mx)); print('CONST Delta <=',show(Del)); print('CONST normE <=',show(EE)); print('CONST Rem <=',show(arb('.7072')*Del/(1-Del)*EE)); print('RESULT constants done')
if part=='E':
    rho=arb('1.06'); half=arb('1.05'); sa=half*(rho+1/rho)/2; sb=half*(rho-1/rho)/2; epsu=0.13; A=64
    c0_,c1_,ncol,NR,SU,SV=[int(v) for v in sys.argv[2:8]]; bad=0
    fac=[arb(1)]
    for k in range(1,80): fac.append(fac[-1]*k)
    def shc(x):
        s=acb(0);x2=x*x;p=acb(1)
        for k in range(0,16): s+=p/fac[2*k+1]; p*=x2
        dd=acb(0);p=x
        for k in range(1,16): dd+=2*k*p/fac[2*k+1]; p*=x2
        d2=acb(0);p=acb(1)
        for k in range(1,17): d2+=2*k*(2*k-1)*p/fac[2*k+1]; p*=x2
        e=arb(0,'1e-12'); return s+acb(e,e),dd+acb(e,e),d2+acb(e,e)   # |x|<4.3: the tails are below 4.3^32/33!*40 < 1e-14
    def fields(u,a,s,ds,c,d2=None):
        cu=u.cos(); x=2*a; pn=[acb(1),cu]; S0=acb(1)/2; S1=acb(0); S2=acb(0); xp=acb(1); xq=acb(0); cpow=cu
        for n in range(1,34):
            if n>=2: cpow=cpow*cu; pn.append(cpow+pn[n-2])
            S1+=2*n*xp*pn[n]/fac[n+2]; S2+=4*n*(n-1)*xq*pn[n]/fac[n+2]; xq=xp; xp=xp*x; S0+=xp*pn[n]/fac[n+2]
        e=arb(0,'1e-9'); S0+=acb(e,e); S1+=acb(e,e); S2+=acb(e,e)    # tail: |p_n| <= n*1.3^n here, (4.3*1.3)^34*34/36! < 1e-12
        G=(4*S0/s).sqrt(); y=c-a*cu; g1=y.exp()/G; g2=(-y).exp()/G; L=ds/s; h_=S1/(2*S0); l1=2*L-cu-h_; l2=cu-h_
        if d2 is None: return y,g1,g2,g1*l1,g2*l2,L-cu,G
        hp=S2/(2*S0)-2*h_*h_; Lp=2*(d2/s-L*L); return y,g1,g2,g1*l1,g2*l2,g1*(l1*l1+2*Lp-hp),g2*(l2*l2-hp)
    NS=24; gx=[arb.legendre_p_root(8,i,True) for i in range(8)]; hw=pi/(2*NS)
    for col in range(c0_,min(ncol,c1_)):
        re=B(half-sa+2*sa*col/ncol,half-sa+2*sa*(col+1)/ncol); Cu=Cy=Ct=0.; dist=max(arb(0),max((-sa+2*sa*col/ncol),(sa-2*sa*(col+1)/ncol),key=float),key=float); sbc=up((sb*sb*(1-(dist/sa)**2)).sqrt()) if dist<sa else sb; Jmax=ymax=thm=0.; Wmax=arb(0); minre=9.; ph=[0,0,0]
        for row in range(NR):
            a=acb(re,B(sbc*row/NR,sbc*(row+1)/NR)); s,ds,d2=shc(2*a); c=s.log()/2
            cum=[[acb(0)]*4]; ac=acb(arb(a.real.mid()),arb(a.imag.mid())); da=a-ac; sc,dsc,d2c=shc(2*ac); cc=sc.log()/2
            for j in range(NS):
                mid=hw*(2*j+1); v0=[acb(0)]*4; v2=[acb(0)]*2; bu=acb(arb(mid.mid(),(hw*arb('2.13')).upper()),arb(0,(hw*arb('1.88')).upper()))
                for (xx,ww) in gx:
                    f0=fields(acb(mid+hw*xx),ac,sc,dsc,cc); f=fields(acb(mid+hw*xx),a,s,ds,c,d2)
                    for i in range(4): v0[i]+=ww*hw*f0[1+i]
                    for i in range(2): v2[i]+=ww*hw*f[5+i]
                b0=fields(bu,ac,sc,dsc,cc); b2=fields(bu,a,s,ds,c,d2)      # Gauss error on the cell: 8 M 4^{-15}/3, M = supremum on the Bernstein ellipse rho=4 (box)
                def E8(z): er=8*up(abs(z))*arb(4)**(-15)/3*hw; assert er.is_finite(); return acb(arb(0,er.upper()),arb(0,er.upper()))
                v0=[v0[i]+E8(b0[1+i]) for i in range(4)]; v2=[v2[i]+E8(b2[5+i]) for i in range(2)]
                vals=[v0[i]+v0[i+2]*da+v2[i]*da*da/2 for i in range(2)]+[v0[i+2]+v2[i]*da for i in range(2)]
                cum.append([cum[-1][i]+vals[i] for i in range(4)])
            T,T2,Ta,T2a=[2*v for v in cum[-1]]; kap=2*pi/T; Omg=T2/T
            for nm,vv in enumerate((kap,2*Omg-kap,kap-Omg)):
                assert vv.real>0; ph[nm]=max(ph[nm],float(up(abs(vv.arg()))))
            U2=s.log()+(2*a).cosh()/s-1; dU=2*(ds/s+2*a-(2*a).cosh()*ds/s**2); W=up(abs(dU/2/kap)*(-g*U2.real/2).exp())
            for j in range(NS):
                for sub in range(SU):
                    so=B(hw*2*(j+arb(sub)/SU),hw*2*(j+arb(sub+1)/SU))
                    for vi in range(SV):
                        im=B(arb(epsu)*(2*vi-SV)/SV,arb(epsu)*(2*vi+2-SV)/SV); u=acb(so,im); y,g1,g2,g1a,g2a,ya,G=fields(u,a,s,ds,c); du=u-hw*2*j
                        I1=cum[j][0]+du*g1; I1a=cum[j][2]+du*g1a; Tha=cum[j][3]+du*g2a
                        if j>=NS//2:  # from the other end: I1 = T/2 - int_u^pi
                            dv=hw*2*(j+1)-u; r1=[cum[-1][i]-cum[j+1][i] for i in range(4)]; R1=r1[0]+dv*g1; R1a=r1[2]+dv*g1a
                            num=-(R1a-R1*Ta/T); I1=T/2-R1
                        else: num=I1a-I1*Ta/T
                        ua=-num/g1; yc=ya+a*u.sin()*ua; tc=Tha+g2*ua-T2a*I1/T
                        Jc=g1*2*pi/T; assert Jc.real>0 and G.real>0, (col,row,j,vi)
                        Cu=max(Cu,float(up(abs(ua)))); Cy=max(Cy,float(up(abs(yc)))); Ct=max(Ct,float(up(abs(tc)))); minre=min(minre,float(Jc.real.lower()))
                        Jmax=max(Jmax,float(up(abs(Jc)))); ymax=max(ymax,float(up(abs(a*u.sin())))); thm=max(thm,float(up(abs(g2-Omg*g1)))); W2=up((-y.real).exp()); Wmax=max(Wmax,up(W*W2),key=float)
        sbf=float(up(sbc)); ok=Cu*sbf*(1+1e-9)<epsu; Y=2*A*sbf*Cy+4*sbf*Ct; bad+=not ok
        lg=float(up((Wmax*arb(Y).exp()).log()/arb(10).log()))
        print('COL %d %d Cu %.4f log10W %.4f ok %s arg %.4f J %.4f yu %.4f th %.4f minJ %.4f'%(col,ncol,Cu+1e-4,lg+1e-4,ok,57.29578*max(ph)+1e-4,Jmax+1e-4,ymax+1e-4,thm+1e-4,minre-1e-4),flush=True)
    print('RESULT columns %d..%d of %d %s'%(c0_,min(ncol,c1_)-1,ncol,'OK' if not bad else 'FAIL'))
