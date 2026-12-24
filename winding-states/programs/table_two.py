# Set two. The seven rows of Table 2 with the printed parameters (table_parameters.txt): I from Bessel functions, the cost of the twist from the analytic bound (4.8);
# all conditions of Section 7 one by one. Table 1 by a search over a grid. Shares no code with table_one.py.
import numpy as np, scipy.special as ss, os, resource
from math import *
def heat(L,t):   # return probability on Z/L
    k=2*pi*np.arange(L)/L
    if L<=2000: return np.array([np.exp(-s*(2-2*np.cos(k))).mean() for s in t])
    out=[]
    for s in t:
        if s<L*L/400.: out.append(ss.ive(0,2*s)+2*sum(ss.ive(j*L,2*s) for j in (1,2)))
        else: h=np.arange(-60,61); out.append(np.exp(-s*4*np.sin(pi*h/L)**2).sum()/L)
    return np.array(out)
def Iheat(d,L,N):   # I = int (pi t)^(-1/2) (p_N p_L^(d-1) - 1/V) dt, t=e^x
    x=np.linspace(-30,log(60.*N*N),2600); t=np.exp(x); y=heat(N,t)*heat(L,t)**(d-1)-1./(N*L**(d-1)); z=np.sqrt(t/pi)*y; return float(np.sum((z[1:]+z[:-1])/2*np.diff(x)))
ok=True; here=os.path.dirname(os.path.abspath(__file__))
for v in [l.split() for l in open(os.path.join(here,'table_parameters.txt')) if l[0]!='#']:
    d,L,m=int(v[0]),int(v[2]),int(v[3]); U=float(v[1]); N=m*L; a1,a2,t,mu=map(float,v[4:8])
    I=Iheat(d,L,N); be=sqrt(U/2)*I; A=L**(d-1); g=t*mu*((1-t/2)*(1-a2**2)/(1+mu)-be); Gam=2*L**d*sin(pi/L)**2; G=Gam*g/2; B=A*L/2
    ka=sqrt(G*B/2/U); nu=4/pi*(a2-a1)*ka; q0=pi*pi/4*exp(-2*nu)*(Gam*t*mu*be+G); T=2*A*N*sin(pi/N)**2; gam=32*U*exp(-ka*a1)/(a1*a1*B)
    M=N//2; cM=2*sqrt(U/2)*N/M**2*(1+log(N)); GM=4*M*A*sin(pi/2/M)**2*g/2; tau=min(GM,a1*a1*T-cM)-N*(M-L//2+1)*q0; Fz=ka*(a1-8/L)
    c=dict(g=g>0,q0=N*q0<=G/16,a1=a1>=16/L,shift=a1/4-pi*L/2/N>4/L+2*pi/N,tau=tau>0,half=tau>0 and 4*exp(-ka*a1)+gam/tau<=.5,T=T+2*gam<=G/2,Fz=Fz>=1.04)
    V=N*A; l1=(log(.1)+Fz-log(3.1*N*sqrt(d*V*U)+1.6*U*N*N))/log(10); l2=(log(.01)+2*Fz-log(2.2*sqrt(d*V*U)))/log(10); good=all(c.values()); ok&=good
    print('ROW %s | I=%.4f F=%.4f log10t1=%.4f log10t2=%.4f sites=%.1e current=%.4f %s'%(' '.join(v),I,Fz,l1,l2,V,2*pi*A/N,'all conditions hold' if good else [k for k in c if not c[k]]),flush=True)
def Iinf(d):   # I_d = int 2 pi^(-1/2) q(x^2)^d dx, q(t)=e^(-2t) I_0(2t)
    from scipy.integrate import quad
    f=lambda x: 2/sqrt(pi)*ss.ive(0,2*x*x)**d; return quad(f,0,3,epsabs=1e-11)[0]+quad(f,3,60,epsabs=1e-11,limit=300)[0]+2/sqrt(pi)*(4*pi)**(-d/2)*60.**(1-d)/(d-1)
for d in (2,3):
    Id=Iinf(d); print('CONSTANT I_%d=%.6f'%(d,Id))
    for U in (.01,.1,.5,1,2,3,4):
        be=Id*sqrt(U/2); tt=np.linspace(.0005,1,1000); G_=lambda a: float(np.max(tt*be*np.maximum(np.sqrt((1-tt/2)*(1-a*a)/be)-1,0)**2)); R=8.
        while not (2*pi/R<1 and G_(2*pi/R)*R>4): R*=1.0002
        print('RANGE %d %g s=%.3f smallest N/L=%d'%(d,U,1-be,ceil(R)),flush=True)
print('RESULT','PASS' if ok else 'CHECK','memory %.0f MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
