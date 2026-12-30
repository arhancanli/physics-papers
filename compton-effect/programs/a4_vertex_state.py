"""(A) photoelectric absorption against Thomson scattering. (B) Norm of the vertex state Theta(t) divided by alpha^3 eps for K = 1 ... 16
(bound of Section 5: no growth with K) in a model: H_el -> p^2 after the kick, momentum law of the 1s state, Gaussian pulse."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from guard import guard, check
guard(300)
a=1/137.035999; mc2=510.99895
def stobbe(Z,keV):                          # one 1s electron, in units of the Thomson cross-section
    I=Z*Z*a*a*mc2/2; xi=np.sqrt(I/(keV-I)); s=2**9*np.pi**2/3*a/Z**2*(I/keV)**4*np.exp(-4*xi*np.arctan(1/xi))/(-np.expm1(-2*np.pi*xi))
    return s/(8*np.pi/3*a**4)
print("A check: hydrogen at threshold (13.6057 eV) sigma =",f"{stobbe(1,a*a*mc2/2*(1+1e-9))*0.66524587:.4e} barn (known 6.30e-18 cm^2 = 6.30e6 barn)")
for name,Z,n,N in [("H",1,1,1),("C",6,2,6),("C, Z_eff=5.7",5.7,2,6)]:
    for keV in [7.457,17.4]:
        K=keV/(2*a*mc2); b=np.sqrt(a)*Z**5/(4*K**3.5)
        print(f"A {name} {keV} keV K={K:.3f}: absorption/(N Thomson) leading={n*b/N:.4g}  Stobbe={n*stobbe(Z,keV)/N:.4g}")
rng=np.random.default_rng(7)
# 1s momentum density ~ 1/(p^2+1/4)^4: sample |p| by inversion on a grid
pg=np.linspace(0,60,400001); cdf=np.cumsum(pg**2/(pg**2+.25)**4); cdf/=cdf[-1]
n=12000; pr=np.interp(rng.random(n),cdf,pg); mu=2*rng.random(n)-1          # angle between p and q
# int_{-inf}^{t} e^{iws}exp(-(eps s)^2/2)ds: quadrature for |nu| = |w|/eps <= 40 (step 0.012, no aliasing), boundary expansion above
# (the quadrature must not be used for large |w|: aliasing)
def part(w,eps,t):
    nu=w/eps; T0=eps*t; g0=np.exp(-T0*T0/2); out=np.empty(w.size,complex); big=np.abs(nu)>40
    z=1j*nu[big]; out[big]=np.exp(z*T0)*g0*(1/z+T0/z**2+(T0*T0-1)/z**3)/eps
    T=np.linspace(-7,T0,int((T0+7)/0.012)+1); wt=np.full(T.size,T[1]-T[0]); wt[[0,-1]]/=2; g=np.exp(-T*T/2)*wt; idx=np.where(~big)[0]
    for i in range(0,idx.size,200): j=idx[i:i+200]; out[j]=np.exp(1j*np.outer(nu[j],T))@g/eps
    return out
c0=1/(np.sqrt(2)*np.pi)
for al,eps in [(1e-3,0.5),(1e-4,0.5),(1e-4,0.1)]:
    for K in [1,2,4,8,16]:
        res=[]
        for t in [0.0,6/eps]:
            # half of the points: nu = (H_el-E_0+(r'-K)/a)/eps Cauchy distributed (resolves the resonance), half uniform on (0,8K)
            # (sampling in r' alone misses the narrow resonance at large K)
            ct=2*rng.random(n)-1; m=n//2
            en=lambda r:(lambda q:q*q+2*q*pr*mu+pr*pr+.25)(np.sqrt(np.maximum(K*K+r*r-2*K*r*ct,1e-12)))
            nu=1.5*np.tan(np.pi*(rng.random(m)-.5)); nu=np.concatenate([nu,np.zeros(n-m)]); r=np.full(n,float(K))
            for _ in range(40): r=np.clip(K-al*(en(r)-eps*nu),-1,9*K)
            r[m:]=8*K*rng.random(n-m); ok=(r>0)&(r<8*K); r=np.where(ok,r,K); E=en(r); h=1e-4; nur=(E+(r-K)/al)/eps
            jac=np.abs((en(r+h)-en(r-h))/(2*h)+1/al)/eps; dens=0.5*jac*1.5/(np.pi*(nur**2+1.5**2))+0.5/(8*K)
            A=part(E+(r-K)/al,eps,t)
            # |2a c_s G|^2: 4a^2 (a eps)^3 (c0^2/(2K)) (c0^2/(2r)) , polarisation mean 2/3, solid angle 4pi, r^2 dr
            f=4*al**2*(al*eps)**3*c0**4/(4*K*r)*(2/3)*4*np.pi*r*r*np.abs(A)**2*ok/dens/(al**3*eps)**2
            on=np.abs(r-K)<=1; res+= [np.sqrt(np.mean(f*on)),np.sqrt(np.mean(f*~on))]
        check(300); print(f"B a={al:.0e} eps={eps} K={K:2d}: t=0 on {res[0]:.4f} off {res[1]:.5f} (off/sqrt(a eps)={res[1]/np.sqrt(al*eps):.3f}) | t=6/eps on {res[2]:.4f} off {res[3]:.5f}")
print(f"B prediction for t large, on shell: {np.sqrt(4*c0**4/4*(2/3)*4*np.pi*2*np.pi*np.sqrt(np.pi)):.4f}")
print("RESULT a4 done")
