# Floating point, needs scipy: |S_0(n e_1)| = (g((n-1)/2)-g((n+1)/2))/2, g(k)=int_0^inf q_t(k) q_t(0)^3 dt, q_t(k)=e^{-t/2}I_k(t/2); compare with 1/4 at n=1 and 8/(pi^2 n^3)
import numpy as np
from scipy.special import ive
u,w=np.polynomial.legendre.leggauss(400); s=(u+1)*7-0; tot={}
def g(k):
    r=0.0
    for a,b in ((0,1),(1,10),(10,100),(100,1e3),(1e3,1e4),(1e4,1e6),(1e6,1e9)):
        x=(np.log(b/a)*(u+1)/2 if a else None); t=(a*np.exp(x) if a else (u+1)/2*b); j=(t*np.log(b/a)/2 if a else b/2)
        r+=(w*j*ive(k,t/2)*ive(0,t/2)**3).sum()
    return r
r=0
for n in (1,3,5,11,21,41,81): v=(g((n-1)//2)-g((n+1)//2))/2; r=v*np.pi**2*n**3/8; print(n,'S0 %.8f'%v,'ratio to 8/(pi^2 n^3): %.5f'%(v*np.pi**2*n**3/8))
print('RESULT free propagator','PASS' if abs(r-1)<2e-3 else 'FAIL')
