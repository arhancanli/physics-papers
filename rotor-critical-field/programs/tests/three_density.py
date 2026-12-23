# flux density of the minimiser for large U/J; checks of the elementary step and of the two alternatives a_T
import numpy as np
from scipy.special import ive, erf
from scipy.integrate import quad
rng=np.random.default_rng(3); worst=9
for it in range(200000):     # any energy e(b) with 0<=e(b)<=K b^2+eps, b=2 pi k/L^2: minimiser of e+b^2/2g2-H b/g2
    g2,K,H=10**rng.uniform(-3,1),10**rng.uniform(-3,2),10**rng.uniform(-2,.5); L=rng.integers(20,200); m=1/(1+2*g2*K); eps=10**rng.uniform(-12,-6)
    # worst energy allowed: 0 below some b0, K b^2+eps above
    q=2*np.pi/L**2; lo=(1-np.sqrt((1-m)+np.pi**2/(m*L**4*H*H)+2*g2*eps/H**2))*H
    k=np.arange(0,min(4000,int(2*H/q)+2)); b=k*q; e=(K*b*b+eps)*(b>rng.uniform(0,1)*H); e[0]=0; G=e+b*b/(2*g2)-H*b/g2
    if len(k)<4000: worst=min(worst,b[np.argmin(G)]-lo)
print("RESULT flux density: smallest (b_min - bound) %.3e (must be >= 0)"%worst)
def p(t): z=2*t; return (ive(0,z) if z<1e6 else 1/np.sqrt(2*np.pi*z))**3
Lap=lambda w:sum(quad(lambda x:w(np.exp(x))*p(np.exp(x))*np.exp(x),x,x+5,limit=200)[0] for x in range(-40,60,5))
s=np.linspace(1e-4,.2499,4000); es=1-np.sqrt(1-4*s)
for UJ,tau in ((.1,.01),(.1,.2),(1,1e-3),(1,.1),(1,.3),(1,.6),(4,.1)):
    r=UJ/2; E=lambda t:erf(tau*np.sqrt(t/r)); g=lambda t:np.sqrt(r/(np.pi*t))*np.exp(-tau**2*t/r)
    nu=Lap(lambda t:tau*(1+E(t))+g(t)); nu2=Lap(lambda t:tau*(2+2*E(t))+g(t)); aT=(s/2*(1-(1+2*es)*nu)).max(); alt=(1-nu2)**2/8 if nu2<1 else 0
    print(f"U/J {UJ} T/J {tau}: nu_T {nu:.4f} nu'_T {nu2:.4f}; a_T/J paper {aT:.4f}, alternative (1-nu')^2/8 {alt:.4f}; T=0: nbar^2/2 {(1-.45534*np.sqrt(r))**2/2:.4f}")
