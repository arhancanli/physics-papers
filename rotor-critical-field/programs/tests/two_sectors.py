# (2.3) with E(A) = minimum over the charge sectors N=-2..2 (two_diagonalisation.py used N=0 only for (2.3)); 2x2 torus and ring of 4, cut 8.
import numpy as np, os
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'two_diagonalisation.py')).read(); exec(src[:src.index('print("== (2.3)')])
rng=np.random.default_rng(23)
for kind in ('ring4','2x2'):
    a=Arr(kind,8,Ns=(-2,-1,0,1,2)); a0=Arr(kind,8); nb=len(a.b)
    for U in (.2,1.,4.):
        E0=a.e0(U,Dmat(a,np.zeros(nb))/2,-nb*1.); m=9; low=0; r=9
        for i in range(25):
            A=rng.uniform(-pi,pi,nb)*rng.choice([.3,1]); D=Dmat(a,A); e=a.e0(U,D/2,-nb*1.); en=a0.e0(U,D/2,-nb*1.); low+=(e<en-1e-7); m=min(m,e-E0-maxW(D,U)[0]); r=min(r,e-E0)
        print(kind,"U/J",U,"fields with the ground state outside N=0:",low,"of 25; min margin of (2.3) %.5f; min E(A)-E(0) %.5f"%(m,r),flush=True)
print("RESULT sector maxrss MB",guard())
