# Theorem 1.2 (c) in the one-particle picture: every hop with the two link modes, matrix (4.6). usage: python3 exchange_hops.py L D UP
import sys, numpy as np, scipy.sparse as sp
from lattice import *
np.set_printoptions(precision=4,suppress=True,linewidth=140)
L,D,up=(int(z) for z in sys.argv[1:4]); S=Four(L,D,up); M=S.M; n=2*L*L; st,rot=3,8; Rs=[]
def low_ext(bond,th):
    x,y,d=bond; i=2*M.index(x,y); B=sp.lil_matrix((n+2,n+2)); B[:n,:n]=M.A(); e,b=.5*np.cos(th),np.sin(th); eta=(0,1.) if d else (-.5**.5,.5**.5)
    B[n,n+1]=e; B[n+1,n]=-e
    for a in (0,1): B[n,i+a]+=b*eta[a]; B[i+a,n]-=b*eta[a]
    return low(B.tocsc(),5)
for k in (0,1):
    M.sg=S.sg0.copy(); F=S.F; g1=g2=9
    for bond in S.path(k):
        x,y,d=bond; x%=L; y%=L; s0=M.sg[x,y,d]
        for t in range(1,st+1): M.sg[x,y,d]=s0*(1-t/st); w,v=low(M.A(),5); F=polar(v[:,:4],F); g1=min(g1,w[4])
        G=np.vstack([F,np.zeros((2,4))])
        for t in range(rot+1): w,v=low_ext((x,y,d),np.pi*t/rot); G=polar(v[:,:4],G); g2=min(g2,w[4])
        F=-G[:n]                                                   # the factor -1 of Section 4.5: b_r anticommutes with the matter operators
        for t in range(1,st+1): M.sg[x,y,d]=-s0*t/st; w,v=low(M.A(),5); F=polar(v[:,:4],F); g1=min(g1,w[4])
    R=S.close(k,F); Rs.append(R); print("exchange",k+1,k+2,"hops",len(S.path(k)),"gap in stages I, III %.4f, in stage II %.4f"%(g1,g2),"det %.6f"%np.linalg.det(R),"distance to a signed permutation %.1e"%swaps(R)); print(R)
c=np.linalg.norm(Rs[0]@Rs[1]-Rs[1]@Rs[0],2); ok=max(swaps(R) for R in Rs)<.1 and all(abs(np.linalg.det(R)-1)<1e-6 for R in Rs) and g2>.3
print("commutator %.4f"%c); print("RESULT exchange_hops:","SIGNED SWAPS" if ok else "NO SIGNED SWAPS")
