# Test: the d functions of program 1 (p1_weight.jmat: eigenvectors of J_y in double precision) against Wigner's explicit sum with 40 digits; all j<=21/2, 40 angles
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, mpmath as mp
from p1_weight import dmat
mp.mp.dps=40; f=lambda n:mp.factorial(n); worst=0.; rng=np.random.default_rng(3); B=np.concatenate([[1e-9,1e-3,np.pi-1e-3,np.pi-1e-9],rng.uniform(0,np.pi,36)])
for j in list(range(1,22,2))+[4]:
    for b in B:
        d=dmat(j,float(b)); c,s=mp.cos(mp.mpf(float(b))/2),mp.sin(mp.mpf(float(b))/2)
        for a in range(0,j+1,1 if j<8 else 3):
            for e in range(j+1): # m=(j-2a)/2 row, n=(j-2e)/2 column
                jm,jmm,jn,jnn=j-a,a,j-e,e # j+m,j-m,j+n,j-n
                p=mp.sqrt(f(jm)*f(jmm)*f(jn)*f(jnn)); t=mp.mpf(0)
                for k in range(0,j+1):
                    q=[jn-k,k,e-a+k,jmm-k] # j+n-k, k, m-n+k, j-m-k ; m-n = e-a
                    if min(q)<0: continue
                    t+=(-1)**(e-a+k)*c**(jn-k+jmm-k)*s**(e-a+2*k)/(f(q[0])*f(q[1])*f(q[2])*f(q[3]))
                worst=max(worst,abs(float(p*t)-d[a,e]))
print('RESULT d functions, largest difference %.1e'%worst,'OK' if worst<1e-12 else 'CHECK SIGNS')
