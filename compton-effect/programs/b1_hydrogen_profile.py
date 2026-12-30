"""Hydrogen, line at large |Q|. (a) the closed formula of S checked by partial waves with exact Coulomb functions (mpmath); (b) distance to the Compton profile in distribution;
(c) position of the maximum against Q^2; (d) coefficient of 1/|Q| from a formula of order one that uses no spectral data."""
import sys; sys.path.insert(0,__import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from guard import guard, rss
guard(300)
import numpy as np, mpmath as mp
from scipy.optimize import brentq
def S(Q,E):                         # density in E' (4Ry), l=a0/2, E'=1/4+k^2, eta=-1/(2k); written from |<k|e^{iQx}|1s>|^2 (Bethe), closed form
    k=np.sqrt(E-0.25); g=.5
    A=(g*g+(Q-k)**2)*(g*g+(Q+k)**2)
    ph=np.exp(-(1/k)*np.arctan2(2*g*k,g*g+Q*Q-k*k))/(-np.expm1(-np.pi/k))
    return 2*ph*Q*Q*(Q*Q+(g*g+k*k)/3)/A**3   # the constant 2 is tested by the partial waves in (a) and by the total weight in (b)
def J(s): return 16/(3*np.pi*(1+4*s*s)**3)
def FJ(s):
    q=2*s; return .5+ (8/(3*np.pi))*(q/(4*(1+q*q)**2)+3*q/(8*(1+q*q))+3*np.arctan(q)/8)
# (a) partial waves
def Spw(Q,E,lmax,rmax=60,n=900):
    k=float(np.sqrt(E-.25)); eta=-1/(2*k)
    x,w=np.polynomial.legendre.leggauss(n); r=(x+1)*rmax/2; w=w*rmax/2
    from scipy.special import spherical_jn
    u=r*np.exp(-r/2)/np.sqrt(2.0); tot=0
    for l in range(lmax+1):
        f=np.array([float(mp.coulombf(l,eta,k*z)) for z in r])          # sin-like, amplitude 1
        I=(w*f*spherical_jn(l,Q*r)*u).sum(); tot+=(2*l+1)*I*I
    return tot/(np.pi*k)              # energy normalisation in E'=k^2: u=sqrt(1/(pi k)) F
c=None
for Q,E,L in [(1.0,1.3,20),(2.0,4.2,26)]:
    a,b=S(Q,E),Spw(Q,E,L,n=420); c=b/a if c is None else c
    print(f"a Q={Q} E'={E}: closed {a:.8f} partial waves {b:.8f} ratio {b/a:.7f} MB {rss(300):.0f}",flush=True)
norm=1.0
for Q in [2.,4.,8.,16.,32.,64.]:
    k=np.concatenate([np.linspace(1e-4,3*Q+10,200001),np.geomspace(3*Q+10,1e4,40001)[1:]]); E=.25+k*k; d=S(Q,E)*norm*2*k
    cum=np.concatenate([[0],np.cumsum((d[1:]+d[:-1])/2*np.diff(k))]); tot=cum[-1]; F=cum+(1-tot)      # all bound states lie below the continuum: weight 1-tot
    s=(E-Q*Q)/(2*Q); kol=max(np.abs(F-FJ(s)).max(),FJ(s[0]))
    Em=brentq(lambda e:np.log(S(Q,e+.02)/S(Q,e-.02)),Q*Q-.3,Q*Q+.1,xtol=1e-9); l1=np.trapezoid(np.abs(d-J(s)*k/Q),k)+(1-tot)
    print(f"b Q={Q:4.0f} continuum {tot:.6f} mean/Q2 (cont) {np.trapezoid(d*E,k)/Q**2:.6f} Kolm {kol:.5f} Q*Kolm {Q*kol:.4f} L1 {l1:.5f} Q*L1 {Q*l1:.4f} | max at E'-Q^2 = {Em-Q*Q:+.5f} (4Ry), relative {(Em/Q/Q-1):+.2e}",flush=True)
# (d) c1(tau)=lim Q(chi-J^): (i/2)∫phi(x)phi(x+tau z)[∫_0^tau V(x+uz)du - tau V(x+tau z)]dx
def c1(tau,n=160):
    # prolate coordinates about the two centres 0 and -tau z: r1=|x|, r2=|x+tau z|
    t,wt=np.polynomial.laguerre.laggauss(80); y,wy=np.polynomial.legendre.leggauss(200)
    a=tau/2; xi=1+t/(a*1.0); w=wt*np.exp(t)/a                       # r1+r2=2a xi
    X,Y=np.meshgrid(xi,y,indexing='ij'); r1=a*(X+Y); r2=a*(X-Y); jac=2*np.pi*a**3*(X*X-Y*Y)
    ph=np.exp(-(r1+r2)/2)/(8*np.pi)
    line=np.log((r1+r2+tau)/(r1+r2-tau))                          # ∫_0^tau du/|x+uz|
    return (jac*ph*(-line+tau*.5*(1/r1+1/r2))*w[:,None]*wy[None]).sum()/2     # times i
Jh=lambda t:np.exp(-t/2)*(1+t/2+t*t/12)
print("d tau: c1 (own formula) | Q|chi-J| from S at Q=16,64")
for tau in [1.,2.,4.,8.]:
    r=[]
    for Q in [16.,64.]:
        k=np.concatenate([np.linspace(1e-4,3*Q+10,200001),np.geomspace(3*Q+10,1e4,60001)[1:]]); E=.25+k*k; d=S(Q,E)*norm*2*k; s=(E-Q*Q)/(2*Q)
        r.append(Q*(np.trapezoid(d*np.exp(1j*tau*s),k)-Jh(tau)))
    print(f"d {tau}: {c1(tau):+.6f}i | "+"  ".join(f"{z.real:+.5f}{z.imag:+.5f}i" for z in r))
# defect from c1: J1(s)=(1/2pi)∫e^{-i tau s} i c1(tau) dtau (c1 odd) -> J1'(0)=(1/pi)∫_0^inf tau c1 dtau; max of J+J1/Q at s*=-J1'(0)/(Q J''(0)); energy 2Q s*
t,wt=np.polynomial.laguerre.laggauss(40); tt=2*t; m=sum(w*np.exp(x)*2*z*c1(z) for x,w,z in zip(t,wt,tt) if x<60)/np.pi
Jpp=-16*24/(3*np.pi); print(f"d defect from c1: E'_max - Q^2 -> {2*m/(-Jpp):+.5f} (4Ry)"); print("RESULT b1 done MB %.0f"%rss())
