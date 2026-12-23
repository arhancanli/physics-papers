# Third set: size of the constants (floating point; ESTIMATES, not bounds on the truth)
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
be=0.2527310098586630
def a(nu,kap):
    if nu>=1: return 0.
    Y=brentq(lambda y:(1-y)/(1+kap*y)-nu,0,1); return quad(lambda y:(1-y)/(1+kap*y)-nu,0,Y)[0]
j=lambda D:max(D+np.sqrt(D*D*(2*m+1)**2+12-m*(m+1)) for m in(0,1,2))
A=lambda jj:a(np.sqrt(be*jj),np.sqrt(6/jj))
j0=j(1/9);a0=A(j0);print("j,beta j,nu,a:",j0,be*j0,np.sqrt(be*j0),a0,"  18a=",18*a0,"  H0/(g^2 lam^2/U)=",18*a0/np.pi)
print("Delta at which beta j=1:",brentq(lambda D:be*j(D)-1,.3,.6))
# finite slot: j -> j/(1-eta_l), eta_l = 1/(l U) in the limit t<<U (rho=3e^{-sU/2})
for f in(1e-6,.1,.5,.9):
    e=brentq(lambda e:A(j0/(1-e))-f*a0,0,1-be*j0-1e-12); print(f"fraction {f} of a needs eta_l<={e:.4f}, l U>={1/e:.1f}, e^(lU)=10^{1/e/np.log(10):.1f}")
print("condition 4 eps_1*6<=1/16 of [PS] Lemma lower alone (unit U=1, l U=11): lam/U<=",1/384/(np.exp(4)*36*10))
mu0=4e-7*np.pi;hb=1.054571817e-34;e=1.602176634e-19
for al in(4e-10,):
    g2=mu0*al*(2*e/hb)**2  # 1/J : (1/2g^2)B^2 with B=2e/hbar * flux , energy = flux^2/(2 mu0 a)
    g2eV=g2*e; T=hb/(2*e)/al**2
    for x,name in((1e-3,"lam^2/U=1 meV (NOT covered)"),(1e-14,"lam=1e-7 U, U=1 eV")):
        H=18*a0/np.pi*g2eV*x; J=2*18*.275*x; Hc=g2eV*J/2*np.log(1/np.sqrt(g2eV*J))
        print(f"a={al}: 1/g^2={1/g2eV:.0f} eV, unit={T:.0f} T; {name}: H_0={H*T:.1e} T; London estimate {Hc*T:.1e} T, ratio {Hc/H:.1e}")
print("hopping norm inside a block by hand: 4 sqrt5 =",4*5**.5,"-> no unpaired kernel state for U/t >",8*5**.5)
print("RESULT done")
