# Theorem 1.1 (iii) in floating point: parallel transport of the four near-zero vectors along two neighbouring exchanges. usage: python3 exchange_fermions.py L D UP STEPS PERTURBATION
import sys, numpy as np
from lattice import *
np.set_printoptions(precision=4,suppress=True,linewidth=140)
L,D,up,st=(int(z) for z in sys.argv[1:5]); p=float(sys.argv[5]); S=Four(L,D,up,perturbation=p); M=S.M; Rs=[]; print("torus",L,"distance",D,"perturbation",p,"levels",S.levels)
for i in (0,1):
    M.sg=S.sg0.copy(); F=S.F; gap=9
    for x,y,d in S.path(i):
        s0=M.sg[x%L,y%L,d]
        for t in range(1,st+1): M.sg[x%L,y%L,d]=s0*(1-2*t/st); w,v=low(M.A(),5); F=polar(v[:,:4],F); gap=min(gap,w[4])
    R=S.close(i,F); Rs.append(R); print("exchange",i+1,i+2,"moves",len(S.path(i)),"smallest gap %.4f"%gap,"det %.6f"%np.linalg.det(R),"distance to a signed permutation %.1e"%swaps(R)); print(R)
c=np.linalg.norm(Rs[0]@Rs[1]-Rs[1]@Rs[0],2); bad=max(swaps(R) for R in Rs); print("commutator %.4f (sqrt3 = %.4f)"%(c,3**.5))
ok=bad<.02 and all(abs(np.linalg.det(R)-1)<1e-6 for R in Rs) and abs(c-3**.5)<.03 and np.round(Rs[0])[0,1]*np.round(Rs[0])[1,0]==-1; print("RESULT exchange_fermions:","SIGNED SWAPS" if ok else "NO SIGNED SWAPS")
