# floating point: the norms of Lemma 5.2 (weights) for theta(h)=p_+, and E(u)-E(F) of Lemma 5.1 for random other flux sets
import numpy as np
from lattice import *
S=Four(26,8,5); M=S.M; L=26; w,V=np.linalg.eigh(dense(M)); U=V[:,w>.5]; X,Y=np.meshgrid(np.arange(L),np.arange(L),indexing="ij"); per=lambda a:np.abs((a+L//2)%L-L//2); ok=True
for x0,name in ((S.P[1],"near a flux"),((8,16),"away from fluxes")):
    d=np.repeat(np.maximum(per(X-x0[0]),per(Y-x0[1])).T.ravel(),2); chi=(1+.2*d)**-3.; al,Z=np.linalg.eigh(U.conj().T@(chi[:,None]*U)); v=Z.conj().T@U.conj().T[:,np.where(d<=1)[0]]
    r=[np.sqrt((np.abs(v[al<=(1+.2*m)**-3.])**2).sum(0).max()) for m in (2,4,6,8,10,12)]; ok&=all(b<a/3 for a,b in zip(r,r[1:])) and r[-1]<1e-4; print(name,"m = 2,4,..,12:",*["%.1e"%z for z in r])
en=lambda M:-.25*np.abs(np.linalg.eigvalsh(dense(M))).sum(); L=14; rng=np.random.default_rng(0); M=Model(L)
for x,y,d in bonds(walk((2,3),(7,0)))+bonds(walk((2,10),(7,0))): M.sg[x,y,d]*=-1
s0=M.sg.copy(); e0=en(M); f0=M.flux(); r=[]
for k in (1,2,4,8,16,40,100,200):
    for t in range(6):
        M.sg=s0.copy()
        for _ in range(k): M.sg[rng.integers(L),rng.integers(L),rng.integers(2)]*=-1
        D=int((M.flux()^f0).sum()); 
        if D: r.append((en(M)-e0)/D)
M.sg=np.ones_like(s0); r.append((en(M)-e0)/4); print(len(r),"samples: smallest change of the fermion energy per misplaced plaquette %.4f"%min(r)); ok&=min(r)>-.18; print("RESULT weights_energy:","AS IN THE PAPER" if ok else "DIFFERENT")
