"""Floating-point control of the mode, written separately from all other programs. Orbits: 8th-order Runge-Kutta in time from pericentre (no parametrisation by an angle u); amplitude variable U (radial speed at the guiding
radius), Gauss-Legendre in U on [0,3]; response integral by the trapezoidal rule in t. Own normalisation from the velocity integral. Compares with the stored vector of program 1.
python check_mode.py a12_vector.npz A theta NU NS L     (used: 24 0.32 48 1200 90)"""
import numpy as np, sys, time
from scipy.integrate import solve_ivp, quad
from scipy.optimize import brentq
from scipy.special import loggamma
t0=time.time(); VEC=sys.argv[1]; A=float(sys.argv[2]); h=.25; TH=float(sys.argv[3]); NU=int(sys.argv[4]); NS=int(sys.argv[5]); LM=int(sys.argv[6])
n=int(round(A/h)); al=np.arange(-n,n+1)*h; K=.5*np.exp(2*(loggamma(1.25+.5j*al).real-loggamma(1.75+.5j*al).real)); sK=np.sqrt(K)
x,w=np.polynomial.legendre.leggauss(NU); U=1.5*(x+1); wU=1.5*w; ls=np.arange(-LM,LM+1)
Iu=np.sqrt(2*np.pi/7); Iw=quad(lambda v:v**6*np.exp(3.5-3.5*v*v),0,8)[0]; C0=1/(Iu*Iw); nodes=[]; mass=0
f=lambda s,y:[y[1],y[0]**-3-1/y[0],y[0]**-2]
for u,wt in zip(U,wU):
    g=lambda r:1+u*u-2*np.log(r)-r**-2; rp=brentq(g,1e-3,1-1e-12) if g(1-1e-12)>0 else 1-u/np.sqrt(2)
    ra=brentq(g,1+1e-12,5000)
    ev=lambda s,y:y[1]; ev.direction=-1
    def ev(s,y): return y[1]
    ev.direction=-1; ev.terminal=True
    so=solve_ivp(f,(0,200),[rp,0,0],method='DOP853',rtol=1e-13,atol=1e-14,events=ev,first_step=1e-4,dense_output=False) ; Th=so.t_events[0][-1]
    s=np.linspace(0,Th,NS+1); so=solve_ivp(f,(0,Th),[rp,0,0],method='DOP853',rtol=1e-13,atol=1e-14,t_eval=s); r=so.y[0]; th=so.y[2]
    kap=np.pi/Th; Om=th[-1]/Th; D=th-Om*s; ww=np.ones(NS+1); ww[0]=ww[-1]=.5; ww/=NS
    Q=np.cos(2*D[None]-np.outer(ls,kap*s))@(ww[:,None]*np.exp(np.outer(np.log(r),-.5+1j*al))); m1=(ww/r).sum()
    mu=np.exp(-3.5*u*u)*u/kap*wt; mass+=2*np.pi*C0*mu*m1; nodes.append((mu,ls*kap+2*Om,Q,m1-(abs(Q)**2).sum(0).min()))
print('normalisation sum - 1 = %.2e ; largest weighted loss of harmonics %.1e ; %.0f s'%(mass-1,max(q[0]*q[3] for q in nodes),time.time()-t0),flush=True)
t=np.arange(-10,42,.02); X=np.exp(t+1j*TH); H=X**4/(1+X**4); xHp=4*X**4/(1+X**4)**2; eta=np.arange(-2*n,2*n+1)*h; Et=np.exp(1j*np.outer(t,eta))*.02; i=np.arange(2*n+1); idx=i[None]-i[:,None]+2*n
def mat(om):
    M=np.zeros((2*n+1,2*n+1),complex)
    for mu,nu,Q,_ in nodes:
        F=(((7*nu-12)[:,None]*H-2*xHp)/(nu[:,None]-om*X))@Et; big=np.nonzero(abs(Q).max(1)>1e-11)[0]
        for l in big: M+=mu*np.outer(Q[l].conj(),Q[l])*F[l][idx]
    return C0*h*M*sK[:,None]*sK
o0=.878886+.127205j; e=1e-3; M=[mat(o) for o in (o0,o0+e,o0-e)]; print('matrices %.0f s'%(time.time()-t0),flush=True); ev,V=np.linalg.eig(M[0]); j=np.argmin(abs(ev-1)); v=V[:,j]; W=np.linalg.inv(V)[j]; M1=(M[1]-M[2])/2/e; d=W@M1@v; g=ev[j]-1
om=o0-g/d; M=mat(om); ev,V=np.linalg.eig(M); j=np.argmin(abs(ev-1)); print('eigenvalue-1 at the new point %.1e'%abs(ev[j]-1)); W=np.linalg.inv(V)[j]; om-=(ev[j]-1)/(W@M1@V[:,j]); v=V[:,j]
z=np.load(VEC); xv=z['x']; av=z['alpha']; k=[int(np.argmin(abs(av-a))) for a in al if abs(a)<=A-4]; sel=abs(al)<=A-4; y=xv[k]; c=(v[sel].conj()@y)/(v[sel].conj()@v[sel]); 
p=abs(v*np.exp(TH*al))**2; print('RESULT own root %.8f %+.8f i ; difference of the vectors relative %.1e ; leading share %.6f ; stored vector: leading share %.6f, theta %s'%(om.real,om.imag,np.linalg.norm(c*v[sel]-y)/np.linalg.norm(y),(p[al<0].sum()+p[al==0].sum()/2)/p.sum(),(lambda q:(q[av<0].sum()+q[av==0].sum()/2)/q[av<20].sum())(abs(xv*np.exp(.32*av))**2),z['theta']))
# mirrored: phase velocity test of the sense: density at two radii
b=v*np.exp(TH*al)*sK
for R in (1.,2.,4.): p_=lambda r:(b*np.exp(1j*al*np.log(r))).sum()/r**.5; q=(np.log(p_(R*1.0001))-np.log(p_(R/1.0001))).imag/(2*np.log(1.0001)); print('R',R,'d phase/d ln R %.3f, pitch angle %.1f, crest angle changes with ln R by %.3f'%(q,np.degrees(np.arctan(2/q)),-q/2))
