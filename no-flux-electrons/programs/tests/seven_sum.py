# The whole sum of Appendix A, written from an own derivation, double precision.  usage: seven_sum.py CONSTANTS.json ...
import json,sys,itertools
import numpy as np
from math import *
from collections import Counter
def loadT(f):
    T=json.load(open(f))
    if 'd' in T: T=dict(eo=T['eo'],ge=T['ge'],J0=T['J0lo'],al=T['al'],kap=T['kaplo'],I=T['Im'],n0=T['n0'],cE=T['cLE'],cO=T['cO'],cR=T['cR'],tauP=T['tauP'],y=T['y'],ns=T['ns'],nsE=T['nsE'],ne=T['ne'],nee=T['nee'],nE=T['nE'],d2pp=T['d2pp'],delta=T['d'],ell=4.,z0=T['z0'])
    else: T['z0']=T['kap']/T['ell']/T['J0']
    return T
# chain counts: brute force on Z^3, sequences of bonds each touching the union of the earlier ones
def chains():
    D=[(1,0,0),(0,1,0),(0,0,1)]
    def bonds(p):
        r=[]
        for d in D:
            q=tuple(a+b for a,b in zip(p,d)); r.append((p,q)); q=tuple(a-b for a,b in zip(p,d)); r.append((q,p))
        return r
    lev=Counter({(frozenset([(0,0,0),d]),frozenset([(0,0,0),d])):1 for d in D})
    N={0:6};closed=pair=0
    for n in (1,2,3):
        nx=Counter()
        for (P,O),m in lev.items():
            for b in set(b for p in P for b in bonds(p)): nx[(P|set(b),O^frozenset(b))]+=m
        lev=nx; N[n]=sum(len(P)*m for (P,O),m in lev.items())
        if n==2:
            c=Counter()
            for (P,O),m in lev.items():
                for u in O:
                    for v in O:
                        if u!=v: c[tuple(a-b for a,b in zip(u,v))]+=m
            pair=max(c.values())
        if n==3: closed=sum(len(P)**2*m for (P,O),m in lev.items() if not O)
    return N,closed,pair
NC,NCL,NPR=chains()
def Nn(n): return NC[n] if n in NC else 3*(n+2)*prod(5*j+6 for j in range(1,n+1))
# ub(theta) by direct quadrature: 1/l integrated exactly in one momentum, Gauss in the others is singular; use heat kernel: 1/l=int e^{-sl}, moments by Bessel
from scipy.special import ive, gamma
beta=sqrt(6)/(192*pi**3)*gamma(1/24)*gamma(5/24)*gamma(7/24)*gamma(11/24)
# polynomial trick of my own: F=M^2/(l(1-th M^2)) = [H(l)-H(0)]/l + H(0)/l, the bracket is a smooth function of l: 3d midpoint rule (periodic, exponentially exact)
_n=48; _p=2*pi*(np.arange(_n)+.5)/_n; _c=2*np.cos(_p); _l=6-(_c[:,None,None]+_c[None,:,None]+_c[None,None,:]); _l=_l.ravel()
def ub(c1,th):
    M=1-c1*_l; H=M*M/(1-th*M*M); H0=1/(1-th); return H0*beta+np.mean((H-H0)/_l)
def star(om,nu):
    sz=np.diag([.5,-.5]);sp=np.array([[0,1.],[0,0]]);best=0
    for a in range(7):
        for b in range(7-a):
            for c in range(7-a-b):
                n=a+b+c;e=lambda m,i:np.kron(np.kron(np.eye(2**i),m),np.eye(2**(n-i)));H=np.zeros((2**(n+1),)*2)
                for i in range(1,n+1):
                    if i<=a+b: x=e(sp,0)@e(sp.T,i);H+=om/2*(x+x.T)
                    if i<=a or i>a+b: H-=nu*e(sz,0)@e(sz,i)
                best=max(best,np.linalg.eigvalsh(H)[-1])
    return best
def star_f(om,nu): q=nu/2/om; return max([1.5*nu]+[om/2*(q+sqrt(q*q*(2*m+1)**2+12-m*(m+1))) for m in(0,1,2)])
CACHE={}
def budget(T,lam,c1,s,th,zeta=None,show=False,exactstar=False,parts=False):
    key=(id(T),lam); dl=[x*lam**n for n,x in enumerate(T['delta'])]; r12=12*lam*T['I']; NT=60
    dl=dl+[T['delta'][0]*(n+1)*r12**n for n in range(len(dl),NT)]
    A=lambda u:2*lam*sum(dl[n]*u**(n+1) for n in range(NT)); B0=lambda u:2*lam*sum((n+1)*dl[n]*u**(n+1) for n in range(NT)); B1=lambda u:B0(u)-2*lam*dl[0]*u
    if key not in CACHE:
        dd=A(1)/2; vs=48*dd/T['kap']
        def Phi(v,u):
            k=2*lam*dl[0]*v;p=0
            for _ in range(60): p=v*exp(v*B1(1))*B1(u*exp(k)*(1+p))
            return (exp(k)-1)*u+p
        w=exp(.1);r=1
        for _ in range(40): r=1/(1-Phi(vs,w*r)/r)
        u=w*r; ce=1/(1-vs*B0(w)/w/.1); f=Phi(vs,w); S2=(A(w*(1+f))-A(w))/vs; PP=max(A(2*u*(1+Phi(vs,2*u)))/2,Phi(2*vs,u)/2/vs); Esl=ce*(S2+PP**2)/2
        e=24*Esl/T['kap']
        y2=2*T['y']; Hb=[0]+[Nn(n)*12*y2**n/factorial(n)*lam**(n+1) for n in range(1,40)]; h=2*sum(Hb); eo,ge=T['eo'],T['ge']
        # broken pairs: fixed point from above
        ro=re=roo=0.
        for _ in range(400):
            rr=ro+re
            ro,re=2*(6*lam*T['tauP']*rr+72*lam*re+sqrt(54)*T['ns']*lam**2+5*Hb[1]*rr+sum(Hb[2:]))/(eo-h),2*(72*lam*ro+sqrt(15*T['nsE']**2+36*T['nE']**2)*lam**2+5*Hb[1]*rr+sum(Hb[2:]))/(ge-h)
        rr=ro+re
        for _ in range(400): roo=2*(lam*(120*(roo+ro)+max(24*(roo+ro),12*sqrt(2)*re))+2*T['ns']*lam**2+2*Hb[1]*(ro+2*rr)+NPR*6*y2**2*lam**3+4*Hb[2]*rr+2*sum(Hb[3:]))/(2*eo-2*h)
        CACHE[key]=(vs,r,ce,u,e,Hb,ro,re,roo,rr,y2)
    vs,r,ce,u,e,Hb,ro,re,roo,rr,y2=CACHE[key]; z=T['z0']/(1+e) if zeta is None else zeta
    r2=ro*ro+re*re; K=lam**2*T['J0']/2
    c0=1-6*c1;m2=c0*c0+6*c1*c1;X=6*th*s*m2;g=s*c0*c1;al=T['al'];om=s*c0*c0-2*z*c0*c1
    if om<=0 or not 0<c1<=1/12: return -9
    nu=4*g+2*al*s*c0*c0+24*z*th*s*c0*c0*c1*c1; v=sqrt(1+X); ST=star if exactstar else star_f
    x,wg=np.polynomial.legendre.leggauss(6); I=sum(a*th/2*ub(c1,th*(b+1)/2) for a,b in zip(wg,x))
    R={}
    R['gain']=z*c0*c0/2*(1-r2)*log(1+X)/X*th; R['noise']=-z*I/8/s; R['star']=-th*ST(om,nu); R['star2']=-6*th*s*c1*c1*ST(1,2*al)
    R['rest2']=-3*th*s*m2*(v-1)/(v*(v+1))-72*g*g*th*th*(1+4*z*c0*c1*th)-6*al*th*g-1.5*al*X*th*s*m2
    D=[2*x/T['kap'] for x in dl]; Dp=[T['n0']]+D[1:]
    rho=lambda N:D[N]+sum(Dp[n]*prod(5*(n+j)+1 for j in range(1,N-n+1))*(y2*lam)**(N-n)/factorial(N-n) for n in range(N))
    Y2=2*(1-sqrt(1-th))
    pp=2/T['kap']*T['d2pp']*lam**2+D[1]*y2*lam+3*T['n0']*(y2*lam)**2; R['kernel part']=-z*Y2*(pp+sum(rho(N) for N in range(4,40)))/sqrt(2)
    R['broken in slot']=-z*Y2*(sqrt((T['cE']*re)**2+(T['cO']*ro)**2+(T['cR']*re)**2)*(1+m2/2)+rr*sum(rho(N)*(sqrt(2*(N+1))+2*m2*(N+1)**1.5) for N in(1,2,3)))
    G=th*s*m2/K
    R['d1']=-G*288*lam*(2*sqrt(2)*roo*re+2*ro*ro); R['d2']=-G*(225*T['ns']*lam**2*roo+12*re*lam**2*(4.25*T['ne']+.75*T['nee'])+18*Hb[1]*r2)
    R['d3']=-G*8*Hb[2]*(2*ro+4*r2); R['d4']=-G*(2*NCL*12*y2**3/6*lam**4+10*Hb[3]*(2*ro+5*r2)); R['d5']=-G*(12*Hb[4]*(2*ro+6*r2)+sum(2*(n+2)*Hb[n] for n in range(5,40)))
    a=sum(R.values()); C1=-log(1-th)/8/s
    if show:
        print('lam %.3g: e %.5f zeta %.6f v* %.4f r %.5f c_e %.5f | r_o %.4e r_e %.4e r_oo %.4e | ratio 12 lam I %.4f, p %.3f, 2u-ratio %.3f'%(lam,e,z,vs,r,ce,ro,re,roo,r12,2*max(r12,12*T['y']*lam),2*u*r12))
        print('  '+' '.join('%s %.3e'%kv for kv in R.items())); print('  a_0 = %.7f   5.571 zeta C1 = %.4f  a at L=1e5: %.7f'%(a,5.571*z*C1,a-z*C1*1.456e-4))
    return R if parts else a
if __name__=='__main__':
    print('chains',NC,'closed',NCL,'pair',NPR,'beta %.14f'%beta)
    from scipy.optimize import minimize
    for f in sys.argv[1:]:
        T=loadT(f); print('CONSTANTS',f)
        for lam,c1,s,th in((1e-4,.0473,.1355,.055),(5e-5,.0476,.138,.105),(2e-5,.0476,.138,.115),(1.15e-4,.0472,.1342,.03)): budget(T,lam,c1,s,th,show=True,exactstar=True)
        for lam in(1.1e-4,1.15e-4,1.2e-4,1.25e-4,1.3e-4):
            o=minimize(lambda p:-1e3*budget(T,lam,p[0]/100,p[1]/10,p[2]/10) if .01<p[2]<5 else 9,(4.7,1.35,.4),method='Nelder-Mead',options=dict(maxiter=60)); print('best a at lam=%.3g: %.3e at'%(lam,-o.fun/1e3),np.round(o.x,3))
    print('RESULT seven_sum done')
