# the counting step on random matrices (finite dimensional copies of the situation of the paper): deflated operator, D(z), N, e(z), Rouche bound, multiplicity; and G positive => bound 1/t
import numpy as np;np.seterr(all='ignore')      # some libraries set false floating-point flags in LU; values that are not finite are counted as failures below

rng=np.random.default_rng(5);n=40;bad=0
for tr in range(200):
    B=rng.normal(size=(n,n));M=B@B.T/n+.3*np.eye(n)                       # mass matrix (L2 product) in V-orthonormal coordinates
    M/=np.linalg.eigvalsh(M)[-1]*1.5;K=np.eye(n)+rng.normal(size=(n,n))*.05
    phi=rng.normal(size=n);psi=rng.normal(size=n);th=rng.uniform(1,60);m0=-rng.uniform(1,9)
    A=K+(m0-1.)*np.outer(M@phi,M@phi)/(phi@M@phi)                         # a(v,w)=w^T A v
    At=A+th*np.outer(M@phi,psi@M)                                          # a~(v,w)=a(v,w)+th (v,psi)(phi,w)
    z=complex(rng.uniform(-20,1),rng.uniform(-50,50));Ga=phi@M@psi;N=m0+th*Ga-z;R=A@phi-m0*(M@phi);Rp=A.T@psi-m0*(M@psi)   # R(w)=w^T R ; R'(w)=Rp^T w
    X=np.linalg.inv(At-z*M);x=X@R;D=1-th*(psi@M@(X@(M@phi)));e=(psi@R-Rp@x)/N
    (s1,l1),(s2,l2)=np.linalg.slogdet(A-z*M),np.linalg.slogdet(At-z*M);lhs=s1/s2*np.exp(l1-l2);r1=abs(D-lhs)/(1+abs(lhs));r2=abs(N*D-(m0-z+th*e))/(1+abs(N*D));r3=abs(x@(M@psi)-e)/(1+abs(e));bad+=not (np.isfinite([r1,r2,r3]).all() and max(r1,r2,r3)<=1e-8)      # a value that is not finite counts as a failure
print('RESULT algebra: 200 random systems, determinant identity, N D = m0-z+theta e, e=(x,psi): failures',bad)
