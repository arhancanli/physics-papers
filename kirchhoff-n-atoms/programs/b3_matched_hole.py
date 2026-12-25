"""Program B3.  (i) A matched hole: one mode, one channel, hole strength chosen from the formula such that S(nu0) = 0; emission and return measured in the TIME domain.
(ii) Closed cavity: a test atom coupled to phi and one coupled to phi + P/omega (as the other atoms are): ratio up/down.  Uses the equations of motion of b2_channels.py."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard
import warnings; warnings.filterwarnings('ignore', category=RuntimeWarning)
from b2_channels import *
from scipy.optimize import fsolve
c,_=model(0.,[[1.,0.],[0.,1.]],1.6); c=c.copy(); c[1]=0          # mode 2 decoupled from the atoms
Jf=lambda v: 1.6*(0.55*v*np.exp(-(v/1.6)**2)+0.25*0.35*v**3*np.exp(-(v/2.1)**2))
def eps(v): # 1 + int_R J/(nu'-v-i0) , principal value by subtraction
    g=2*nu*Jf(nu); pv=((g-2*v*Jf(v))/(nu**2-v**2)*wt).sum()+2*v*Jf(v)*np.log((vm-v)/(vm+v))/(2*v); return 1+pv+1j*np.pi*Jf(v)
from numpy.polynomial.legendre import leggauss
def Gam(v,G): 
    k=(2/np.pi)*G*G*np.exp(-(nu/5.)**2); kv=(2/np.pi)*G*G*np.exp(-(v/5.)**2)
    pv=((k-kv)/(nu**2-v**2)*wt).sum()+kv*np.log((vm-v)/(vm+v))/(2*v); return np.pi/2*kv-1j*v*pv      # Gam^(v) = i v int kk/(v^2-nu^2) + pi kk/2
def S1(v,G): e=eps(v); return 1+1j*np.pi*v*(2/np.pi)*G*G*np.exp(-(v/5.)**2)*e/(1-e*(v*v+1j*v*Gam(v,G)))
best=None
for v in np.linspace(.5,2.5,9):
    for G in (.3,.6,.9,1.2):
        s,i,ok,_m=fsolve(lambda q:(lambda z:[z.real,z.imag])(S1(q[0],q[1])),[v,G],full_output=True)
        if ok==1 and .3<s[0]<4 and .05<s[1]<3 and best is None: best=s
v0,G=best; print('matched hole: nu0 %.5f, hole strength %.5f, |S(nu0)| = %.1e; eps(0)-1 = %.2f'%(v0,G,abs(S1(v0,G)),(2*Jf(nu)/nu*wt).sum()))
kp=np.zeros((2,2,n)); kp[0,0]=G*np.sqrt((2/np.pi)*np.exp(-(nu/5.)**2)*wt); net=Net(c,kp)
for beta in (1.,4.):
    nB=1/np.expm1(beta*nu)
    for sig,t0,t in ((0.05,80.,160.),(0.025,130.,260.)):
        f=packet(v0,sig,0); X,Pp,U,V,F,H=net.back(f*np.exp(1j*nu*(t-t0)),t)
        em=(np.abs(U)**2*nB+np.abs(V)**2*(nB+1)).sum()+(np.abs(H)**2).sum()+(abs(X[0])**2+abs(Pp[0])**2)/2-(np.conj(X[0])*Pp[0]).imag
        comm=(abs(U)**2-abs(V)**2).sum()+(abs(F)**2-abs(H)**2).sum()+2*(np.conj(X[0])*Pp[0]).imag*(-1 if False else 1)
        back=(np.abs(net.fwd(f*np.exp(1j*nu*t0),t))**2).sum()
        print('beta %g packet width %.3f: photons emitted %.6f, Bose(nu0) %.6f, Bose averaged %.6f, fraction coming back %.2e, |vacuum/start part| %.1e, commutator %.6f'%(beta,sig,em,1/np.expm1(beta*v0),(f[0]**2*nB).sum(),back,(abs(F)**2).sum(),comm),flush=True)
# closed cavity
kp0=np.zeros((2,2,n)); c2,_=model(0.,[[1.,0.],[0.,1.]],1.6); net=Net(c2,kp0); uvec=np.array([.8,.6])
def detector(v,kind,tau=22.,t0=120.,dt=0.02):   # D = int g(s) e^{i v s} Phi(t0+s) ds, Gaussian window; <D D^*> with signs gives up / down
    T=t0+4.5*tau; N=int(round(T/dt)); y=[np.zeros(2,complex),np.zeros(2,complex),np.zeros((2,n),complex),np.zeros((2,n),complex),np.zeros((2,n),complex),np.zeros((2,n),complex)]
    l0x=uvec*so if kind!='x' else uvec; TT=0.
    def f(z,u):
        d=list(net.row(*z,u)); s=T-u-t0
        if abs(s)<4.5*tau:
            h=np.exp(-s*s/(2*tau*tau))*np.exp(1j*v*s); e=np.exp(-1j*nu*u); d[0]=d[0]+h*uvec*so
            if kind=='E': q=np.einsum('k,ksn->sn',uvec/Om,c2); d[2]=d[2]+h*q*e.conj(); d[3]=d[3]+h*np.einsum('k,ksn->sn',uvec/Om,c2.conj())*e
        return d
    for _ in range(N):
        k1=f(y,TT); k2=f([a+dt/2*b for a,b in zip(y,k1)],TT+dt/2); k3=f([a+dt/2*b for a,b in zip(y,k2)],TT+dt/2); k4=f([a+dt*b for a,b in zip(y,k3)],TT+dt)
        y=[a+dt/6*(p+2*q+2*r+z) for a,p,q,r,z in zip(y,k1,k2,k3,k4)]; TT+=dt
    return y
beta=3.; nB=1/np.expm1(beta*nu)
def second(y,x2,p2): # <D D^*> and <D^* D>
    X,Pp,U,V=y[:4]; lx=sum(abs(X[k])**2*x2[k]/(2*Om[k])+abs(Pp[k])**2*p2[k]*Om[k]/2 for k in (0,1)); im=sum((np.conj(X[k])*Pp[k]).imag for k in (0,1))
    DD=(abs(U)**2*(nB+1)+abs(V)**2*nB).sum()+lx+im; dd=(abs(U)**2*nB+abs(V)**2*(nB+1)).sum()+lx-im; return DD,dd
for kind in ('phi','E'):
    for v in (0.8,1.6,2.4):
        y=detector(v,kind); r=[]
        for st in (((1,1),(1,1)),((20,2),(3,30))): DD,dd=second(y,*st); r.append(dd/DD)
        print('test atom on %s, w_d %.1f: up/down %.5e (hot start %.5e), e^(-beta w_d) %.5e, with the window e^(-beta w)(1+beta^2/(4 tau^2)) %.5e'%(kind,v,r[0],r[1],np.exp(-beta*v),np.exp(-beta*v)*(1+beta**2/(4*22.**2))),flush=True)
print('RESULT done')
