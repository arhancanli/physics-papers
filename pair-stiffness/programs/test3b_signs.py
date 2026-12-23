"""Test 3b. On random matrices: (1) sign and constant of the second-order energy (9.5) in the proof of Proposition 2.4;
(2) the constant 1/2 of the infrared bound (7.10), obtained from the pointer inequality: it is nearly attained and never exceeded."""
import sys
import numpy as np
rng=np.random.default_rng(3); n=14
E=np.sort(np.concatenate([[0.],rng.uniform(.4,3,n-1)])); H=np.diag(E); om=np.eye(n)[0]
J=rng.normal(size=(n,n)); J=1j*(J-J.T)           # imaginary, self-adjoint
eta=.3; dE=E[:,None]-E[None,:]; G=1j*dE/(dE**2+eta**2)*J   # G=int g(s) e^{isH}J e^{-isH} ds
w,v=np.linalg.eigh(G)
f=lambda e,s:(lambda U:(om@U.conj().T@(H+e*J)@U@om).real)((v*np.exp(1j*s*e*w))@v.conj().T)
m=E/(E**2+eta**2); mu=np.abs(J[:,0])**2; e=1e-4
a1=f(e,1)/e**2; a2=-np.sum((2*m-E*m*m)*mu); ok=abs(a1-a2)<1e-2*abs(a2) and abs(f(e,-1)/e**2-a2)>1
print("second order, U=e^{+i eps G}: %.5f  U=e^{-i eps G}: %.5f  formula -int(2m-Em^2)dmu: %.5f  exact -int dmu/E: %.5f"%(f(e,1)/e**2,f(e,-1)/e**2,-np.sum((2*m-E*m*m)*mu),-np.sum(mu[1:]/E[1:])))
print("2m-Em^2 = (1/E)(1-eta^4/(E^2+eta^2)^2):",np.abs((2*m-E*m*m)[1:]-(1-eta**4/(E[1:]**2+eta**2)**2)/E[1:]).max()<1e-12)
# pointer: H >= z X - a z^2/2 for all z (best a) => |<OX>| <= (1/2)sqrt(a C), C=<[O,[H,O]]>, ground vector om; ratio must be <=1
worst=0
for _ in range(300):
    k=6; e=np.sort(np.concatenate([[0.],rng.uniform(.2,2,k-1)])); X=rng.normal(size=(k,k)); X=X+X.T; X[0,0]=0; O=rng.normal(size=(k,k)); O=O+O.T
    if rng.random()<.5: O[1:,0]=X[1:,0]/e[1:]*(1+.05*rng.normal(size=k-1)); O[0,1:]=O[1:,0]
    a=max(-2*np.linalg.eigvalsh(np.diag(e)-z*X)[0]/z**2 for z in np.concatenate([np.logspace(-2.5,2,120),-np.logspace(-2.5,2,120)]))
    worst=max(worst,abs(O[0]@X[:,0])/(.5*np.sqrt(a*2*np.sum(e*O[:,0]**2))))
print("pointer: max |<OX>| / ((1/2) sqrt(a C)) = %.4f (claim <=1, sharp)"%worst); ok=ok and .99<worst<=1+1e-6; print("RESULT "+("ok" if ok else "FAILED")); sys.exit(0 if ok else 1)
