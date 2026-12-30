# Theorem 1.1 (i) in floating point: number of levels with |E|<1 against the number of vortices, for random signs and with one bond switched to s; the pattern with a vortex in every plaquette; controls
import numpy as np
from lattice import Model,dense
rng=np.random.default_rng(1); eq=tot=0; worst=0
for L1,L2 in ((4,4),(5,6),(8,8),(7,10)):
    for t in range(60):
        M=Model(L1,L2); M.sg=np.where(rng.random((L1,L2,2))<(.5 if t%2 else .12),-1.,1.)
        n=int(M.flux().sum()); c=int((np.abs(np.linalg.eigvalsh(dense(M)))<1-1e-9).sum()); worst=max(worst,c-n); eq+=c==n; tot+=1
        # a move: a bond between two plaquettes of which one carries a vortex
        F=M.flux(); x,y=rng.integers(L1),rng.integers(L2)
        if F[x,y]!=F[(x-1)%L1,y]: M.sg[x,y,1]*=rng.uniform(-1,1); c=int((np.abs(np.linalg.eigvalsh(dense(M)))<1-1e-9).sum()); worst=max(worst,c-n); tot+=1; eq+=c==n
print("arrangements",tot,"; largest (levels in the gap) - (vortices):",worst,"; equality in",eq)
r=[]
for hx in (1,-1):
    for hy in (1,-1):
        M=Model(4,4); M.sg[:,1::2,0]=-1; M.sg[3,:,0]*=hx; M.sg[:,3,1]*=hy; assert M.flux().all(); r.append(int((np.abs(np.linalg.eigvalsh(dense(M)))<1-1e-9).sum()))
print("4x4 torus, 16 vortices, levels for the four boundary conditions:",r)
M=Model(12,12,m=3.); M.sg[3:9,5,1]=-1; triv=np.abs(np.linalg.eigvalsh(dense(M))).min(); print("control, trivial phase m=3, two vortices: lowest |E| =",round(triv,4))
ok=worst<=0 and min(r)==12 and max(r)==16 and triv>.9; print("RESULT count_levels:","AS IN THE PAPER" if ok else "DIFFERENT")
