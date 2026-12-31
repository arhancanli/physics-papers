# Second program for four lines of eliashberg.py: gap function and Z by iteration, energy formula of Bardeen and Stephen.
import numpy as np
from scipy.optimize import brentq
def ker(T,sp,M,mu):
    n=np.arange(M); w=np.pi*T*(2*n+1); l=lambda k: sum(L/(1+(2*np.pi*T*k/O)**2) for L,O in sp); f=1/(1+(w/4)**6) if mu else 0*w
    A=l(n[:,None]-n[None]); B=l(n[:,None]+n[None]+1); tl=np.array([l(np.arange(M-j,M+j+1)).sum() for j in range(M)]); return w,A-B,A+B-2*mu*np.outer(f,f),tl
def top(T,sp,M,mu):
    w,m,p,tl=ker(T,sp,M,mu); k=np.pi*T; Z=1+k*(m.sum(1)+tl)/w; return np.linalg.eigvals(k*p/w[None]/Z[:,None]).real.max()-1
def dF(T,sp,M,mu,a):
    w,m,p,tl=ker(T,sp,M,mu); k=np.pi*T; D=a/(1+w*w); ZN=1+k*(m.sum(1)+tl)/w; old=[]
    for it in range(60000):
        r=np.hypot(w,D); Z=1+k*(m@(w/r)+tl)/w; N=k*(p@(D/r))/Z; e=np.abs(N-D).max(); d=N-D; old.append((d@d)**.5)
        if it%12==11 and old[-1]<old[-2]: q=old[-1]/old[-2]; D=D+d/(1-min(q,.995))   # geometric jump
        else: D=N
        if e<1e-12: break
    r=np.hypot(w,D); Z=1+k*(m@(w/r)+tl)/w; return 2*k*((r-w)*(Z-ZN*w/r)).sum()
for nm,sp,mu in (('lam=1 mu=0',[(1.,1.)],0.),('lam=2 mu=0',[(2.,1.)],0.),('lam=1 mu=.1',[(1.,1.)],.1),('lead-like two peaks mu=.12',[(1.,.51),(.55,1.)],.12)):
    T=.1
    for _ in range(4): M=int(14/(2*np.pi*T)); g=np.geomspace(.6*T,2.5*T,12); v=[top(x,sp,M,mu) for x in g]; i=max(j for j in range(12) if v[j]>0); T=brentq(lambda x:top(x,sp,M,mu),g[i],g[i+1],xtol=1e-14)
    M=int(14/(2*np.pi*T)); T=brentq(lambda x:top(x,sp,M,mu),.9*T,1.1*T,xtol=1e-14)
    q=[2*dF((1-x)*T,sp,M,mu,3*T*x**.5)/x**2 for x in (.025,.05)]; dC=2*q[0]-q[1]
    e=[dF(z*T,sp,min(800,int(M/z)),mu,2*T) for z in (.06,.09)]; E=e[0]+(e[0]-e[1])*36/45
    g=2*np.pi**2/3*(1+sum(a for a,b in sp)); print('%-28s Tc=%.4f jump=%.3f Ec/gTc2=%.4f R=%.4f'%(nm,T,dC/g/T**2,E/g/T**2,E/dC),flush=True)
