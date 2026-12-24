# One-link integral formula of SU(3) against Haar samples at generic complex J, and bound (a1): |int W tr(UV)| <= sqrt3 |V| N_3(x)
import numpy as np
from math import factorial as F
rng=np.random.default_rng(2)
def haar(n):
    z=rng.normal(size=(n,3,3))+1j*rng.normal(size=(n,3,3)); q,r=np.linalg.qr(z); d=np.diagonal(r,axis1=1,axis2=2); q=q*(d/abs(d))[:,None,:]; return q/np.linalg.det(q)[:,None,None]**(1/3)
def ser(J,K=9):
    H=J@J.conj().T; X=np.trace(H).real; Y=(X*X-np.trace(H@H).real)/2; Z=np.linalg.det(H).real; D=2*np.linalg.det(J).real
    return sum(2*X**j*Y**k*Z**l*D**n/(F(j+2*k+3*l+n+2)*F(k+2*l+n+1)*F(j)*F(k)*F(l)*F(n)) for j in range(K+6) for k in range(K) for l in range(5) for n in range(K))
wm=0
for t in range(6):
    J=(rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)))*rng.choice([.15,.3,.5]); v=[]; 
    for b in range(60): U=haar(4000); g=np.exp(2*np.einsum('nij,ij->n',U,J.conj()).real); v.append(g.mean())
    v=np.array(v); s=ser(J); z=(v.mean()-s)/(v.std()/60**.5); wm=max(wm,abs(z)); print("series %.5f Haar %.5f +- %.5f"%(s,v.mean(),v.std()/60**.5))
w=0
def dZ(J,V,h=1e-4): return (ser(J+h*V)-ser(J-h*V))/(2*h)   # = 2 Re int W tr(U V^+)
for t in range(1500):
    J=(rng.normal(size=(3,3))+1j*rng.normal(size=(3,3))); 
    if t%2: J=np.eye(3)*np.exp(1j*rng.uniform(0,.4))+.3*J
    x=rng.uniform(.01,.5); J*=np.sqrt(3)*x/np.linalg.norm(J); V=J+rng.normal(size=(3,3))*rng.choice([0,.1,1])*x; V=V/np.linalg.norm(V)
    w=max(w,dZ(J,V,1e-4*x)/dZ(x*np.eye(3),np.eye(3)/np.sqrt(3),1e-4*x))
print("largest deviation formula/Haar %.1f sigma; (a1): largest ratio to the scalar value %.6f (must be <= 1)"%(wm,w))
print("RESULT one-link formula","PASS" if wm<4.5 and w<=1+1e-6 else "FAIL")
