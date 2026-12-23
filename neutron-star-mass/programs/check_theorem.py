# Floating-point test of Theorem 3.1 by direct integration of the TOV equations (the iteration of the proof is not used).
# usage: check_theorem.py balls | crossed | surface
#  balls   : random balls at least as dense as B (with an equation of state, or layered without one): an equal-mass B-star must exist
#            with every mass shell at least as large and no larger pressure.
#  crossed : control. eps_B is SMALLER than eps_A only below a crossing point: the conclusion must fail.
#  surface : control. The surface condition (S) is violated (surface exponent g=n/(n+1), n=3.2): the conclusion must fail.
import sys,numpy as np,warnings
from scipy.integrate import solve_ivp
from scipy.optimize import brentq,minimize_scalar
warnings.filterwarnings('ignore'); pi=np.pi; rng=np.random.default_rng(11); part=sys.argv[1]
def ball(eps,pc,pend=1e-13,dense=True,rtol=1e-11): # variable z=ln p, unknowns ln r^2 and m/r^3
    e=eps(pc,0.); u0=1e-10/(e+pc); w0=4*pi/3*e; p0=pc-(e+pc)*(w0+4*pi*pc)*u0/2
    def f(z,y):
        p=np.exp(z); u=np.exp(y[0]); w=y[1]; e=eps(p,np.sqrt(u)); du=-2*p*(1-2*u*w)/((e+p)*(w+4*pi*p))/u; return [du,(4*pi*e-3*w)*du/2]
    s=solve_ivp(f,[np.log(p0),np.log(pend)],[np.log(u0),w0],method='DOP853',rtol=rtol,atol=1e-13,dense_output=dense)
    u=np.exp(s.y[0,-1]); return u**1.5*s.y[1,-1],np.sqrt(u),s,(np.log(p0),np.log(pend))
stiff=lambda p,r=0:1+p
soft=lambda p,r=0:1+3*p
crust=lambda p,r=0:np.where(p<.05,(p/.05)**.6*.8+1.5*p,.875+p-.05) # surface exponent g=0.6<3/4
def compare(B,A,pc):
    M,R,sA,(a,b)=ball(A,pc); ps=np.exp(np.linspace(np.log(1e-8),np.log(pc),110)); Ms=np.array([ball(B,q,dense=False,rtol=1e-8)[0] for q in ps]); i=np.nonzero((Ms[:-1]<M)&(Ms[1:]>=M))[0]
    if len(i)==0: return None
    q=brentq(lambda x:ball(B,x,dense=False)[0]-M,ps[i[0]],ps[i[0]+1],xtol=1e-13); MB,RB,sB,(c,d)=ball(B,q)
    zA=np.linspace(a,b,6000); yA=sA.sol(zA); mA=np.exp(1.5*yA[0])*yA[1]; rA=np.exp(yA[0]/2); zB=np.linspace(c,d,6000); yB=sB.sol(zB); mB=np.exp(1.5*yB[0])*yB[1]; rB=np.exp(yB[0]/2)
    g=np.linspace(.002,.999,900)*M; cube=lambda m,rr:np.interp(g,m,rr**3/m)
    return (cube(mB,rB)/cube(mA,rA)).min()**(1/3)-1,(np.interp(g,mB,np.exp(zB))-np.interp(g,mA,np.exp(zA))).max()/pc,RB/R
if part=='balls':
    good=n=falling=0; lowr=9.; highp=-9.
    for name,B in (('eps=1+p',stiff),('eps=1+3p',soft),('surface exponent 0.6',crust)):
        for kind in ('barotropic','layered'):
            for _ in range(8):
                pc=np.exp(rng.uniform(np.log(.03),np.log(1000))); a=rng.uniform(0,2,3); q=np.exp(rng.uniform(-4,4,3)); k=rng.uniform(4,40); ph=rng.uniform(0,6)
                A=(lambda p,r:B(p)*(1+sum(a*.5*(1+np.tanh(6*np.log(p/q)))))) if kind=='barotropic' else (lambda p,r:B(p)*(1+a[0]*(1+np.sin(k*r+ph))))
                if kind=='barotropic': falling+=ball(A,pc*1.01,dense=False)[0]<ball(A,pc,dense=False)[0]
                x=compare(B,A,pc); n+=1
                if x is not None: good+=x[0]>-1e-7 and x[1]<1e-7; lowr=min(lowr,x[0]); highp=max(highp,x[1])
    print("balls %d, conclusion holds for %d, barotropic stars on a falling branch %d, min r_B/r_A-1 = %.0e, max (p_B-p_A)/p_c = %.0e"%(n,good,falling,lowr,highp)); print("RESULT check_theorem balls","OK" if good==n else "FAIL")
if part=='crossed':
    sup=lambda E:max(ball(E,q,dense=False,rtol=1e-9)[0] for q in np.exp(np.linspace(np.log(.1),np.log(60),160))); MA=sup(stiff); bad=0
    for k in (.8,.5): MB=sup(lambda p,r=0:k+3*p); bad+=MB<MA; print("eps_A=1+p, eps_B=%.1f+3p (B less dense only for p<%.2f): largest masses A %.5f, B %.5f"%(k,(1-k)/2,MA,MB))
    print("RESULT check_theorem crossed","OK (conclusion fails, as it must)" if bad==2 else "FAIL")
if part=='surface':
    n=3.2; B=lambda p,r=0:p**(n/(n+1))+n*p; A=lambda p,r=0:2*p**(n/(n+1))+n*p
    def low(E): # smallest mass on a grid of central pressures, then refined
        f=lambda x:ball(E,np.exp(x),pend=np.exp(x)*1e-22,dense=False,rtol=1e-10)[0]; x=np.linspace(np.log(1e-9),np.log(3e-1),70); v=[f(y) for y in x]; i=min(max(int(np.argmin(v)),1),68)
        return minimize_scalar(f,bounds=(x[i-1],x[i+1]),method='bounded',options=dict(xatol=1e-4)).fun
    a,b=low(A),low(B); print("smallest mass: A (twice the rest density of B) %.4f, B %.4f"%(a,b)); print("RESULT check_theorem surface","OK (conclusion fails, as it must)" if a<b else "FAIL")
