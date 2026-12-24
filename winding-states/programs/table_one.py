# Set one. Table 2: explicit conditions of Section 7 for k=1, best a1, a2, t, mu on a grid, smallest N/L of a list; guaranteed times in units of hbar/J (J=1).
# Table 1: smallest N/L for k=1 as L -> infinity, by root finding. Constants I_d by extrapolation of finite tori.
import numpy as np, resource
from math import *
from scipy.optimize import minimize_scalar, brentq
def Isum(d,L,N):
    e1=2-2*np.cos(2*pi*np.arange(N)/N); eL=2-2*np.cos(2*pi*np.arange(L)/L)
    per=eL if d==2 else (eL[:,None]+eL[None,:]).ravel(); s=0.
    for q in zip(*np.unique(np.round(per,12),return_counts=True)):
        z=e1+q[0]; z=z[z>1e-13]; s+=q[1]*np.sum(z**-.5)
    return s/(N*L**(d-1))
CW={}
def CW1(N):   # C(W_M) divided by the cross-section, M = N/2, from the spectrum
    if N not in CW:
        M=N//2; p=2*pi*np.arange(1,N)/N; F=(np.sin(M*p/2)/(M*np.sin(p/2)))**2
        CW[N]=float(np.sum(2*np.abs(np.sin(p/2))*(1-np.sqrt(np.maximum(1-F,0)))))
    return CW[N]
def cond(d,U,L,N,a1,a2,t,mu,I):
    r=U/2; S1=L**(d-1); beta=sqrt(r)*I; g=t*mu*((1-t/2)*(1-a2*a2)/(1+mu)-beta)
    if g<=0: return None
    B=L**d/2; Gam=2*L**d*sin(pi/L)**2; G=Gam*g/2; kap=sqrt(G*B/2/U); nu=4/pi*(a2-a1)*kap
    q=pi*pi/4*exp(-2*nu)*(Gam*t*mu*beta+G)
    if N*q>G/16: return None
    T1=2*S1*N*sin(pi/N)**2; gam=32*U*exp(-kap*a1)/(a1*a1*B)
    M=N//2; cM=sqrt(r)*CW1(N); GM=4*M*S1*sin(pi/2/M)**2*g/2
    tau=min(GM,a1*a1*T1-cM)-N*(M-L//2+1)*q
    if tau<=0 or 4*exp(-kap*a1)+gam/tau>.5: return None
    if T1+2*gam>G/2 or a1/4-pi*L/(2*N)<=4/L+2*pi/N or a1<16/L: return None
    f=kap*(a1-8/L)
    if f<1.04: return None
    V=N*S1; le=-f+log(3.1*N*sqrt(d*V*U)+1.6*U*N*N); le1=-2*f+log(2.2*sqrt(d*V*U))
    return f,(-le+log(.1))/log(10),(-le1+log(.01))/log(10),G
def best(d,U,L):
    for mm in [20,30,40,50,60,70,80,90,100,120,150,200,300,500,1000]:
        N=mm*L; I=Isum(d,L,N); b=None
        for a2 in np.arange(.2,.96,.05):
            for a1 in np.arange(.1,a2-.02,.05):
                be=sqrt(U/2)*I; y=1-a2*a2
                if y<=be: continue
                for t in (.2,.4,.6,.8,1.):
                    yy=(1-t/2)*y
                    if yy<=be: continue
                    mu=round(sqrt(yy/be)-1,4); c=cond(d,U,L,N,a1,a2,t,mu,I)
                    if c and (b is None or c[1]>b[0][1]): b=(c,a1,a2,t,mu)
        if b and b[0][1]>0: return mm,I,b
    return None
ok=True
for d,U,L in ((2,.01,100),(2,.1,100),(2,.1,200),(2,.5,400),(3,.1,60),(3,1.,60),(3,3.,100)):
    R=best(d,U,L); ok&=R is not None
    if R: mm,I,(c,a1,a2,t,mu)=R; print('ROW %d %g %d %d %.2f %.2f %.1f %.4f | I=%.4f F=%.4f log10t1=%.4f log10t2=%.4f G=%.3g'%(d,U,L,mm,a1,a2,t,mu,I,c[0],c[1],c[2],c[3]),flush=True)
x=Isum(2,400,400),Isum(2,800,800); y=Isum(3,60,60),Isum(3,120,120); Id={2:2*x[1]-x[0],3:(4*y[1]-y[0])/3}
print('CONSTANTS I_2=%.6f I_3=%.6f limits of U/J: %.3f %.3f'%(Id[2],Id[3],2/Id[2]**2,2/Id[3]**2))
for d in (2,3):
    for U in (.01,.1,.5,1,2,3,4):
        be=Id[d]*sqrt(U/2)
        def g(R):
            y=1-(2*pi/R)**2
            f=lambda t: -t*be*max(sqrt(max((1-t/2)*y/be,0))-1,0)**2
            return -min(minimize_scalar(f,bounds=(lo,lo+.25),method='bounded').fun for lo in (0,.25,.5,.75))-4/R
        R=8.
        while g(R)<=0: R*=1.1
        print('RANGE %d %g s=%.3f smallest N/L=%d (%.2f) as proved=%d content of (a) from %d'%(d,U,1-be,ceil(brentq(g,R/1.1,R)),brentq(g,R/1.1,R),ceil(560/(1-be)**3),ceil(108/(1-be)**2)))
print('RESULT','PASS' if ok else 'CHECK','memory %.0f MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
