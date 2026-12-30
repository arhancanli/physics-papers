"""(A) the bound of Section 10 for the potential seen by a fast electron, tested for a Gaussian packet; (B) photoelectric absorption against Thomson scattering, leading formula; (C) range of K."""
import sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from guard import guard,check
guard(300)
import numpy as np
# A: f(r) = | |x+2Qr|^{-1} e^{-ip^2 r} phi |^2, phi Gaussian, variance per coordinate s2(r) = s0^2 + r^2/s0^2 (velocity 2p)
def f(r,Q,s0=1.0):
    s=np.sqrt(s0**2+r*r/s0**2); R=2*Q*r
    n=4000; h=12*s/n; x=(np.arange(n)+0.5)*h
    rho=4*np.pi*x*x*np.exp(-x*x/(2*s*s))/(2*np.pi*s*s)**1.5
    if R<1e-9: ang=1/x**2
    else: ang=np.log((x+R)/np.maximum(np.abs(x-R),1e-9))/(2*x*R)
    return (rho*ang).sum()*h
for Q in [4,16,64,256]:
    rs=np.logspace(-5,4,300); v=np.array([f(r,Q) for r in rs])
    sup=(v/np.minimum(1,((1+rs)/(Q*rs))**2)).max(); out=[]
    for eps in [1.0,0.1]:
        g=v*(1+eps*rs)**-4*rs; I=((g[1:]+g[:-1])/2*np.diff(np.log(rs))).sum(); out.append(I/(1/Q+1/(eps*Q*Q)))
    print(f"A Q={Q}: sup f/min(1,((1+r)/(Qr))^2)={sup:.3f}  integral/(1/Q+1/(eps Q^2)) eps=1,0.1: {out[0]:.3f} {out[1]:.3f}")
# B: hydrogenic K shell, sigma_ph = (2^8 pi/3) alpha a0^2 Z^5 (Ry/w)^{7/2} per electron, sigma_T = (8 pi/3) alpha^4 a0^2 per electron
al=1/137.035999
for name,Z,frac in [("H",1,1.0),("He(Z=2, unscreened)",2,1.0),("C (K shell, unscreened)",6,2/6)]:
    for keV in [7.46,17.4]:
        w=keV*1e3/13.605693; K=keV/(2*al*510.99895)
        r=2**8/3*np.pi*al*w**-3.5/(8*np.pi/3*al**4)*Z**5*frac
        print(f"B {name} {keV} keV K={K:.2f}: ratio={r:.4f}  closed form alpha^(1/2) Z^5 frac/(4 K^3.5)={al**.5/(4*K**3.5)*Z**5*frac:.4f}")
print("C alpha^(-1/9)=%.2f"%(al**(-1/9)))
print("RESULT b3 done, MB=%.0f"%check(300))
