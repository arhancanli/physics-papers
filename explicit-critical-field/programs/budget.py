# All constants of the certificate in one place (floating point with small outward allowances); used by cert1.py and by the design loop.
# notation as in the paper: q=(1+C)/2, w=sum sin^2, omega=1-C=2(1-q), E=6 omega.
import numpy as np
from design import KS,BK,Grid,etr
pi=np.pi
class Row:
    """constants common to all cells of a row"""
    def __init__(s,a=1.0e4,sl=1e-19,Df=1600,K1=120,thc=.02,thz=.003,th4=.0005,n1=3000,tau=80.,m0=.3,f=.2,IM=69,rh=130,mumax=4.75,nstar=.01*.1875,st=.1,the=.1,cl=55.,T6=4e4):
        s.__dict__.update(locals());del s.__dict__['s']
        s.th=pi/(2*a);s.v=(Df/2)**3;s.D=Df+2+2*rh
        # flux side: theta_B = 1/20, 27 colour classes, eps from f eps^2 = 27 m_+^2 sl/(4 theta_B)
        s.mp=2*1.05*a+2*n1+3
        s.eps=(27*s.mp**2*sl/(4*.05)/f)**.5;eps=s.eps
        s.epsS=(3**.5*s.th/2)*(1+1/a)+eps/2
        s.kap=nstar/2*(1-nstar/2)*(1-1e-9)
        s.e1=1/K1+11/K1**2+45/K1**3+th4+1e-5
        s.cs=.5*(pi/Df)**2
        s.errE=cl/a+.5*eps**2             # in 6G+mu rho
        s.errGp=.29*eps+s.th**2/4        # |G_p-G|
        s.errz=3*s.th**2                 # zeta lower bounds
        s.efx=.02;s.y=.05;s.r=.5
        s.cf=(1-s.efx)*s.r*s.y
        s.lam=np.sqrt(sl*(1-s.y)*.449)/(s.y*s.r);s.sig=sl/s.lam
        s.H0=s.lam*s.cf
        s.nt=2*1.05*a+s.D+2
        s.E8=27*(2*s.nt+1)**3/(4*a**3)*s.D**3*1.03*K1*sl   # times H0k^2, per direction
def torus_I(n1):  # torus mean of q^{2 n1}(12(1-q)+zeta)^{-1/2}: integral <= 3/(2 pi^2 n1)(1+4e-4) (heat kernel), torus and zeta corrections below 1.5% for L >= 2.3e5
    return 3/(2*pi*pi*n1)*1.02
class Cell:
    """design d on the rectangle [mu1,mu2]x[r1,r2]; G >= Gl(mu,rho)"""
    def __init__(s,row,al,be,eta,L,mu,rho,Gfun=None,eta2=None):
        s.R=row;s.al=np.array(al);s.be=np.array(be);s.eta=eta;s.L=L;s.mu=mu;s.rho=rho
        s.T6=min(1.32e4/L,1.2e5);s.cE=max(eta-2/3+.014,0)/4*1.15;s.eta2=eta2 if eta2 else eta*1.10
        mc=(mu[0]+mu[1])/2
        s.Gfun=Gfun if Gfun else (lambda m,r:(etr(mc)+(6+mc)/12*(m-mc)-m*r-row.errE)/6)
        s.P1=row.m0**-.25;s.h1m=s.al.sum();s.H0=s.h1m*s.P1
        zs=[1-2*r for r in rho];s.zmax=max(zs)
        s.a0max=12/12**.5+max(-m*z for m in mu for z in zs)+1e-6
        s.M2=2*s.a0max+row.m0
    def integrals(s,g):
        R=s.R;W=g.W;w=g.w;h1=s.al@g.QK;Ps=s.be@g.QB
        zc=(s.rho[0]+s.rho[1])/2;mc=(s.mu[0]+s.mu[1])/2;G=s.Gfun(mc,zc);z=1-2*zc
        s.branch=0 if 1-4*zc>=4*G-4/3 else 1
        ze=(1-4*zc) if s.branch==0 else 4*G-4/3
        M0=12*G-mc*z-6*ze*g.C+R.m0;s.M0min=M0.min();sq=np.sqrt(M0)
        I=lambda f:float((W*f).sum())
        s.J0=I(w*Ps**2*sq);s.J1=I(w*Ps**2/sq);s.J2=I(w*Ps**2*g.C/sq)
        s.Jph=I(w*Ps*h1);s.Japh=I(w*np.abs(Ps)*h1);s.Jhh=I(w*h1**2);s.JhhC=I(w*h1**2*g.C);s.Jh4=I(w*h1**4);s.Jh4n=I(h1**4)
        s.Jhd=I(h1**2)
        s.h1=h1;s.Ps=Ps
    def margin(s,KJ,extra=0.,verbose=False):
        R=s.R;L=s.L;e=R.epsS;H=s.H0;z2=s.zmax**2
        sE=(1/R.m0**.5-1/s.M2**.5)/(s.M2-R.m0)
        slopeG=1-.75*L-L/(1-R.e1)*6*s.J1+(L/(1-R.e1)*(12*s.J2-3*z2*sE*s.Jhh) if s.branch else 0)
        slopeZ=-3*s.J2+z2/4*6*sE*s.JhhC
        # constants C4..C8
        rat=1+1.8*pi/R.Df/R.m0**.5
        Xh=s.h1m**4*rat
        eP=R.eP if hasattr(R,'eP') else 1e-4
        C4=1.5*(1+1/R.thz)*(1+e*e)*2*e*e*H**2
        C5=.375*(1+1/R.thc)*(36*e*e*s.zmax*s.Jh4n/R.m0+4*e*e*Xh+144*e**4*H**4)
        r05=min(max(s.rho),.5)
        C6=(s.T6+KJ/2)*2*e*e
        C7=288*H**6/(R.K1**2*R.v*R.th4)+613*H**6*(R.D+2)**3/(R.K1*R.v**2)+4/(R.K1*H**2*R.v)**.5+1e-6
        C8=0. # averaged separately
        t=np.linspace(0,pi,4001);R1=np.trapezoid(np.exp(-R.tau*np.sin(t)**2),t)/pi;R0=R1**3*1.001
        RX=1.03*.5*np.sqrt(6*s.a0max/R.kap)*R0+3.5*e+1e-5 if s.cE>0 else 0.
        out=[]
        for m in s.mu:
            for r in s.rho:
                z=1-2*r;G=s.Gfun(m,r);a0=12*G-m*z+3*R.th**2
                ze=((1-4*r) if s.branch==0 else 4*G-4/3)-R.errz
                I1=.5*s.J0+.5*((a0+R.m0)*s.J1-6*ze*s.J2)
                Ei=((s.M2-R.m0-a0)*s.Jhh+6*ze*s.JhhC)/R.m0**.5+(a0*s.Jhh-6*ze*s.JhhC)/s.M2**.5;Ei/=(s.M2-R.m0)
                C2=(I1-z*s.Jph+z*eP*s.Japh+z2/4*Ei)/(1-R.e1)
                C3=(1+R.thc)*.25*z*s.Jh4+extra
                val=s.eta*r-(r-G)-R.errGp-L*(.75*G+C2+C3+C4+C5+C6+C7)-s.cE*RX
                out.append(val/s.eta2)
                if verbose and m==s.mu[0] and r==s.rho[0]: print('  C1 %.4f C2 %.4f C3 %.4f C4 %.5f C5 %.5f C6 %.5f C7 %.5f RX %.4f cE %.3f slopes %.3f %.3f'%(.75*G,C2,C3,C4,C5,C6,C7,RX,s.cE,slopeG,slopeZ))
        s.sG,s.sZ=slopeG,slopeZ
        return min(out)
    def orderneed(s):
        R=s.R
        Itor=torus_I(R.n1);noise=.5*np.sqrt((12+R.mumax)/(R.kap*(1-R.st)))*Itor
        ec=.5*(R.th*np.sqrt(1.5*R.n1)+R.eps*np.sqrt(R.n1/6))**2
        return ((noise+1e-6)/(1-R.f)+ec/R.the)/(1-R.the),ec   # order at a good window needed (without the excess term)
