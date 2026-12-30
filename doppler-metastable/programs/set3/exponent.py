# large-deviation exponent with the exact jump law: root q(u)>0 of  r+(u)(e^q M-1)+r-(u)(e^-q M-1)+(d-1)R(0)(M-1)=0, M=sinh q/q.  ln T = (1/(2eps)) int q du
import numpy as np, math
import sys,os;sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from barrier import B
def Mm1(q): return np.where(q<1e-3,q*q/6,np.sinh(q)/np.maximum(q,1e-9)-1)
def qroot(rp,rm,o,qmax=60):
    lo=np.full_like(rp,1e-9);hi=np.full_like(rp,qmax)
    f=lambda q:(rp*(np.exp(q)*(Mm1(q)+1)-1)+rm*(np.exp(-q)*(Mm1(q)+1)-1)+o*Mm1(q))/q
    for _ in range(80):
        m=(lo+hi)/2;g=f(m)>0;hi=np.where(g,m,hi);lo=np.where(g,lo,m)
    return (lo+hi)/2
def c(theta,d=3,L=None):
    A=2*theta;K=1+A*A;s=(np.arange(200000)+.5)/200000;U=L or 400*(1+A);u=U*s**3 if L is None else L*s;w=3*U*s*s/200000 if L is None else L/200000
    q=qroot(1/((u+A)**2+1),1/((u-A)**2+1),(d-1)*2/K);return float((q*w).sum())/2,float(q.max())
if __name__=="__main__":
    print("theta=|delta|/Gamma: exponent c (ln T = c/eps): exact jump law | diffusion | max q")
    for t in(.05,.1,.25,.5,.75,1,1.5,2,3,5): x,m=c(t);print(f"{t:5} {x:8.4f} {B(t,1):8.4f} {m:6.2f}   d=2: {c(t,2)[0]:8.4f}")
    # finite-eps Kramers with exact q (a=b+1/2, X=a+5b)
    for eps in(.1,.07,.05,.04,.03):
        b=1/(2*eps);a=b+.5;X=a+5*b;n=20000;x=(np.arange(n)+.5)*X/n;c0=a*a+b*b
        q=qroot(1/((x+a)**2+b*b),1/((x-a)**2+b*b),2*2/c0);print(eps,"int_0^X q dp =",round(float(q.sum()*X/n),3))
