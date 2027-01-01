"""Graphite, straight layers: charge taken up while the salt profile is still building up, against the steady profile used in the table (floating point).
Front held at the lithium potential and at 1 M. Full equations: i = kappa (dPhi/dx + b dln c/dx), b = 2RT chi (1-t+)/F; anion flux N = -D dc/dx - (1-t+) i/F, f dc/dt = -dN/dx;
store in equilibrium: Phi = U(theta), theta = 0 where Phi > U(0), theta = 1 where Phi < U(1). Implicit in time, finite volumes."""
import numpy as np
from bound import C
from scipy.linalg import solve_banded
from cellnumbers import kL,kM,kss,U,W,F,R,x0,x1,mAh
RHO=F*33133*(x1-x0); TG=np.linspace(0,1,4001); UG=U(TG); Th=lambda p:np.interp(-p,-UG,TG); dTh=lambda p:(Th(p+1e-5)-Th(p-1e-5))/2e-5
FAKE=[0.]
def table(f,T):   # transport data on a grid of salt contents
    c=np.linspace(.005,1.5,1500); v=np.array([f(z,T) for z in c]); return lambda x:[np.interp(x,c,v[:,j]) for j in range(4)]
def newton(p,tt,K,src,q0):
    """finite volumes for p = Phi: flux_j = K_j (p_j - p_{j-1}) + src_j, p_{-1} = 0 at the front"""
    n=len(p)
    for it in range(400):
        r=K*np.diff(np.r_[0.,p])+src; r=r-np.r_[r[1:],0]-q0*(Th(p)-tt); ab=np.zeros((3,n)); ab[1]=K+np.r_[K[1:],0]-q0*dTh(p)+1e-9*q0; ab[0,1:]=-K[1:]; ab[2,:-1]=-K[1:]
        d=solve_banded((1,1),ab,-r); m=np.abs(d).max(); p=p+d*min(1,.05/m if m>0 else 1)*(1 if it<30 else .5 if it<80 else .15)
        if m<1e-8: return p
    raise SystemExit("no convergence, last step %.1e V"%m)
def run(f,T,times,fp=.5,s=.5,tau=1.,L=2e-4,n=100,dt=1.,pulse=None,Dfac=1.,I=None,sg=None,settled=None):
    """charge in mAh/cm2 at the given times; pulse=(on,off) in s; I: constant current instead of the held front (stops when the front reaches zero), sg: electronic conductivity at the inner faces"""
    dx=L/n; q0=RHO*s*dx/dt; p=np.full(n,UG[0]); tt=np.zeros(n); c=np.ones(n); out=[]; t=0.; g=np.r_[dx/2,np.full(n-1,dx)]; X=table(f,T); G0=fp/tau/g; v=fp*dx/dt; q=0
    if settled is not None:   # settled salt: the unknown is w = W(Phi), i = dw/dx, and Phi is read back from it (a slope of 1e-3 keeps this unique when all salt is used)
        pg=np.linspace(0,1.5,30001); wg=settled(pg); wg=wg+1e-3*wg[-1]*pg; back=lambda w:np.interp(w,wg,pg); hold=Th; T2=lambda w:hold(back(w)); w=np.full(n,np.interp(UG[0],pg,wg))
        while t<max(times)-1e-9:
            for it in range(600):
                d_=(T2(w+1e-7)-T2(w-1e-7))/2e-7; r=G0*np.diff(np.r_[0.,w]); r=r-np.r_[r[1:],0]-q0*(T2(w)-tt); ab=np.zeros((3,n)); ab[1]=G0+np.r_[G0[1:],0]-q0*d_; ab[0,1:]=-G0[1:]; ab[2,:-1]=-G0[1:]
                d=solve_banded((1,1),ab,-r); m=np.abs(d).max(); w=w+d*min(1,.004/m if m>0 else 1)*(1 if it<30 else .5 if it<80 else .15)
                if m<1e-10: break
            else: raise SystemExit('settled: no convergence %.1e'%m)
            tt=T2(w); t+=dt
            if any(abs(t-z)<dt/2 for z in times): out.append(RHO*s*tt.sum()*dx/mAh)
        return out,0.
    while t<max(times)-1e-9:
        on=pulse is None or t%sum(pulse)<pulse[0]-1e-9; old=c
        for outer in range(200):
            cc=np.r_[1.,c]; ka,D,td,tp=X(.5*(cc[1:]+cc[:-1])); b=2*R*T*td*(1-tp)/F; K=ka*G0; src=K*b*np.diff(np.log(cc))
            if sg is not None: e=np.r_[0,1/sg]*dx; K=1/(1/K+e); src=K*(b*np.diff(np.log(cc))+I*e)
            K1,s1=K[0],src[0]
            if I is not None or not on: K[0]=0; src[0]=I if I is not None else 0
            p=newton(p,tt,K,src,q0); i=K*np.diff(np.r_[0.,p])+src; De=D*Dfac*G0; an=(1-tp)*i/F/1000
            ab=np.zeros((3,n)); ab[1]=v+De+np.r_[De[1:],0]; ab[0,1:]=-De[1:]; ab[2,:-1]=-De[1:]; rhs=v*old+np.r_[an[1:],0]-an; rhs[0]+=De[0]; raw=solve_banded((1,1),ab,rhs); new=np.maximum(raw,.005); d=np.abs(new-c).max(); c=new if d<1e-5 else c+(new-c)*(.7 if outer<20 else .3 if outer<80 else .1)
            if d<1e-5: break
        else: raise SystemExit('salt and potential do not agree, %.1e M'%d)
        FAKE[0]+=v*(new-raw).sum()*dt*1000*F/mAh   # salt created by the lower limit 0.005 M, as charge
        if I is not None and p[0]-(I-s1)/K1<0: return q,(1-c).sum()*dx*fp*1000*F/mAh
        tt=Th(p); t+=dt; q=RHO*s*tt.sum()*dx/mAh
        if any(abs(t-z)<dt/2 for z in times): out.append(q)
    return (q if I is not None else out),(1-c).sum()*dx*fp*1000*F/mAh
if __name__=="__main__":
    fm=lambda a:" ".join("%.2f"%x for x in a); D3=dict(L=3e-4,n=150)
    for T in (298.15,318.15):
        for nm,f in (("A",kL),("B",kM)):
            a,l=run(f,T,(300,600,900),**D3); w=W(f,T,1.)[0]; b=run(f,T,(300,600,900),settled=w,**D3)[0]; print("%.0f K %s, half-half layers 0.3 mm deep, mAh/cm2 in 5,10,15 min: settled salt %s; salt building up %s; salt missing at the end %.2f"%(T,nm,fm(b),fm(a),l),flush=True)
    for nm,f in (("A",kL),("B",kM)):
        w=W(f,298.15,1.)[0]; print("298 K %s, 10 min, pores 0.15, 0.2, 0.3, 0.4, 0.6 mm deep: settled %s; building up %s"%(nm,fm(run(f,298.15,(600,),L=z*2e-6,n=z,settled=w)[0][0] for z in (75,100,150,200,300)),fm(run(f,298.15,(600,),L=z*2e-6,n=z)[0][0] for z in (75,100,150,200,300))),flush=True)
        print("   0.3 mm, half steps in time and depth %s; pulses on/off 5/1, 20/5, 60/15 s: %s"%(fm(run(f,298.15,(600,),L=3e-4,n=300,dt=.5)[0]),fm(run(f,298.15,(600,),pulse=z,**D3)[0][0] for z in ((5,1),(20,5),(60,15)))),flush=True)
    L=3*mAh/(RHO*.65); xf=np.arange(1,50)*L/50; k1=kss(kL,1.,298.15)*.35/5.5
    for m in (10,20,40):
        o=[]
        for z in (np.full(49,215.),k1*xf/(L-xf)): FAKE[0]=0; o+=[run(kL,298.15,(60*m*.995,),fp=.35,s=.65,tau=5.5,L=L,n=50,dt=60*m/400,I=3*mAh/(60*m),sg=z)[0],FAKE[0]]
        print("   coating .35/5.5, 3 mAh/cm2 in %d min, constant current, instant reaction, charge until the front reaches zero: metal %.2f, graded %.2f mAh/cm2 (salt created by the lower limit: %.3f, %.3f)"%(m,o[0],o[2],o[1],o[3]),flush=True)
    U2=lambda y:(lambda x:1.9793*np.exp(-39.3631*x)+.2482-.0909*np.tanh(29.8538*(x-.1234))-.04478*np.tanh(14.9159*(x-.2769))-.0205*np.tanh(30.4444*(x-.6103)))(x0+(x1-x0)*y)
    for T in (298.15,318.15):
        for nm,f in (("A",kL),("B",kM)):
            w=W(f,T,1.)[0]; ka=max(f(z,T)[0] for z in np.linspace(.3,1.,71)); z=(RHO*600)**.5/mAh; print("%.0f K %s, any shape, 10 min: voltage of the paper %.2f, other published voltage fit %.2f; strict value with the largest kappa (%.2f S/m, salt up to 1 M) %.1f"%(T,nm,C(lambda y:w(U(y)),1500)*z,C(lambda y:w(U2(y)),1500)*z,ka,C(U,1500)*ka**.5*z),flush=True)
    k=kL(1.,298.15)[0]; print("TEST salt held at 1 M everywhere (diffusion x 10^5), 0.8 mm: %.2f, plain formula with kappa .3031 sqrt(rho kappa T) = %.2f"%(run(kL,298.15,(600,),L=8e-4,n=400,Dfac=1e5)[0][0],.3031*(RHO*k*600)**.5/mAh))
