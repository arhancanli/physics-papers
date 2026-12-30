"""Written separately from a2: (A) hydrogen by partial waves on a radial grid, without a closed formula; (B) decrease of the
photoelectric term at high energy; (C) kinematics of a free electron, non-relativistic shift against the law of Compton."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from guard import guard, check
guard(300)
# (A) H_l = -d2/dr2 + l(l+1)/r^2 - 1/r on a grid r = i h, Dirichlet at R; units l = a0/2, 4Ry
def jl_all(L,x):                                   # spherical Bessel by downward recurrence
    n=L+30; a=np.zeros_like(x); b=np.full_like(x,1e-30); out=[None]*(L+1); xs=np.maximum(x,1e-12)
    for l in range(n,0,-1):
        c=(2*l+1)/xs*b-a; a,b=b,c
        big=np.abs(b)>1e100
        if big.any():
            f=np.where(big,1e-100,1.0); a=a*f; b=b*f
            for m in range(L+1):
                if out[m] is not None: out[m]=out[m]*f
        if l-1<=L: out[l-1]=b.copy()
    s=np.where(x>1e-6,np.sin(xs)/xs,1-x*x/6); c1=np.where(x>1e-3,np.sin(xs)/xs**2-np.cos(xs)/xs,x/3)
    use=np.abs(s)>np.abs(c1); sc=np.where(use,s/np.where(out[0]==0,1,out[0]),c1/np.where(out[1]==0,1,out[1]))
    return [o*sc for o in out]
def spec(Q,L,R=30.0,n=600):
    h=R/(n+1); r=h*np.arange(1,n+1); u=r*np.exp(-r/2)/np.sqrt(2.0)      # radial 1s: int u^2 = 1
    j=jl_all(L,Q*r); Es=[];Ws=[]
    for l in range(L+1):
        M=np.diag(2/h**2+l*(l+1)/r**2-1/r)-np.diag(np.ones(n-1)/h**2,1)-np.diag(np.ones(n-1)/h**2,-1)
        e,U=np.linalg.eigh(M); a=(U.T@(j[l]*u))*np.sqrt(h); Es.append(e); Ws.append((2*l+1)*a*a); check(300)
    return np.concatenate(Es),np.concatenate(Ws)
for Q in [1.0,2.0,3.0]:
    E,w=spec(Q,int(10*Q)+14); E0=E[np.argmin(E)]; coh=w[np.argmin(E)]
    d=[]
    for tau in [1,2,4]:
        ch=(w*np.exp(1j*tau*(E-E0-Q*Q)/(2*Q))).sum(); t=tau/2; J=np.exp(-t)*(1+t+t*t/3); d.append(abs(ch-J)*Q)
    print(f"A Q={Q}: total={w.sum():.5f} mean/Q^2={(w*(E-E0)).sum()/Q**2:.5f} coherent={coh:.4e} exact {(1+Q*Q)**-4:.4e}  Q*|dchi| tau=1,2,4: "+" ".join(f"{x:.4f}" for x in d))
# (B) high-energy density of |<E|p_z|1s>|^2 from the exact 1s photoeffect (Stobbe) in Bohr units: f(eps) ~ dipole strength
for lam in [1e1,1e2,1e3,1e4,1e5]:
    q=np.sqrt(4*lam-1); eps=1+q*q
    f=2**7*np.exp(-4/q*np.arctan(q))/(3*eps**4*(-np.expm1(-2*np.pi/q)))   # df/d(E/R): limit Q -> 0 of Bethe's formula, eps^2/(eps^2)^3
    dens=f*4*lam/4*4                                                       # |<p>|^2 dE' up to a constant factor
    print(f"B lambda={lam:.0e}: density*lambda^(5/2)={dens*lam**2.5:.4f}")
# (C) free electron at rest: solve (k-k')/a=|k-k'|^2, compare with 4 pi a (1-cos) and with the closed second term
a=1/137.035999
for keV in [1,17.4,50,100]:
    K=keV/(2*a*510.99895); 
    for th in [90,180]:
        c=1-np.cos(np.radians(th)); lo,hi=0,K
        for _ in range(200):
            m=(lo+hi)/2
            if (K-m)/a>(K-m)**2+2*K*m*c: lo=m
            else: hi=m
        d=2*np.pi*(1/m-1/K); lC=4*np.pi*a*c; second=lC/c/2*d*d/((2*np.pi/K)*(2*np.pi/m))
        print(f"C {keV} keV, {th} deg, K={K:.3f}: shift/Compton-1={d/lC-1:.3e}, minus second term {(d-second)/lC-1:.1e}, estimate c(w/mc2)^2/2={c*(keV/511)**2/2:.3e}")
print("RESULT a3 done")
