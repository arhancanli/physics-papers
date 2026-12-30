"""Hydrogen, exact dynamic structure factor (closed formula of Bethe, 1930): total weight, mean energy, weight of the unshifted line,
distance of the characteristic function to the Compton profile. Units: length a_0/2, energy 4 Ry."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from guard import guard
guard(200)
def cont(Q,k):                      # density in E'=1/4+k^2 of |<k|e^{iQx}|0>|^2
    K=2*Q; q=2*k; eps=1+q*q          # Bohr units, energies in Rydberg above the ground state
    ang=np.arctan2(2*q,K*K-q*q+1)
    f=2**7*eps*(eps+3*K*K)*np.exp(-2/q*ang)/(3*(((K+q)**2+1)*((K-q)**2+1))**3*(-np.expm1(-2*np.pi/q)))   # df/d(E/R)
    return 4*f*K*K/eps               # S dE/R, E/R = 4E'
def disc(Q,nmax=400):               # n-shell weights (Bethe): f_n
    n=np.arange(2,nmax+1,dtype=float); K=2*Q
    a=(n-1)**2+(n*K)**2; b=(n+1)**2+(n*K)**2
    f=2**8*n**5*(n*n-1)*(3*(n*K)**2+n*n-1)*np.exp((n-3)*np.log(a)-(n+3)*np.log(b))/3
    en=1-1/n**2; return en/4, f*K*K/en
for Q in [0.5,1,2,4,8,16,32,64]:
    k=np.concatenate([np.linspace(1e-6,2*Q+20,400001)]); E=0.25+k*k; S=cont(Q,k); w=S*2*k
    I=lambda g:np.trapezoid(w*g,k); en,sn=disc(Q); sn=sn*1.0
    tail=3e3; k2=np.geomspace(2*Q+20,1e5,200001); w2=cont(Q,k2)*2*k2; E2=.25+k2*k2
    F0=1/(1+Q*Q)**2                  # form factor <phi,e^{iQx}phi>, xi=1/2: (1+Q^2)^-2 with 4 xi^2=1
    tot=F0**2+sn.sum()+I(1)+np.trapezoid(w2,k2); mean=(sn*en).sum()+I(E)+np.trapezoid(w2*E2,k2)
    r=[]
    for tau in [0.5,1,2,4,8]:
        ph=lambda e:np.exp(1j*tau*(e-Q*Q)/(2*Q))
        ch=F0**2*ph(0)+(sn*ph(en)).sum()+I(ph(E))+np.trapezoid(w2*ph(E2),k2); xi=.5
        J=np.exp(-xi*tau)*(1+xi*tau+(xi*tau)**2/3); d=abs(ch-J); r.append((d*Q, d/(tau*np.sqrt(2)/(2*Q))))
    print(f"Q={Q:5.1f} total={tot:.6f} mean/Q^2={mean/Q**2:.6f} coherent={F0**2:.3e} bound={F0**2+sn.sum():.3e}  Q*|dchi|:"," ".join(f"{x:.3f}" for x,_ in r)," ratio to bound max",f"{max(y for _,y in r):.3f}")
print("RESULT a2 done")
