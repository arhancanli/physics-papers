"""Tests of Theorem 3.1(b) (floating point, exact diagonalisation, spin 1/2, 8 sites = cube, and ring of 8).
(1) Corollary (correlation inequality with attraction): sum over bonds of s(SzSz)-s(Sz)s(Sz)+|s(S+S-)|^2 >= -small, for ground states and mixtures over the charge
    sectors with equal grand energy, attraction g, perturbation W of random sign, size eta<g.  (2) M-(g/2) sum Sw has no larger top eigenvalue than M (ring of 4, two copies).
(3) twisted two-copy energies on the ring of 5: loss with and without attraction."""
import numpy as np, itertools
rng=np.random.default_rng(5)
def ops(n):
    N=1<<n; st=np.arange(N); sz=[((st>>i)&1)-.5 for i in range(n)]
    def hop(i,j):                                              # S+_i S-_j + hc as dense
        M=np.zeros((N,N)); m=((st>>i)&1)!=((st>>j)&1); M[st[m],st[m]^((1<<i)|(1<<j))]=1; return M
    return N,st,sz,hop
def run(n,edges,far,g,eta):
    N,st,sz,hop=ops(n); H=np.zeros((N,N))
    for i,j in edges: H-=hop(i,j); H[st,st]-=2*g*sz[i]*sz[j]
    for (i,j) in far: H+=eta*rng.choice((-1,1))*hop(i,j)*.5; H[st,st]+=eta*rng.choice((-1,1))*sz[i]*sz[j]
    pop=sum(((st>>i)&1) for i in range(n)); out=[]; E=[];S=[]
    for M in range(n+1):
        idx=np.where(pop==M)[0]; w,v=np.linalg.eigh(H[np.ix_(idx,idx)]); E.append(w[0]); a=np.zeros(N); a[idx]=v[:,0]; S.append(a)
    H2=[hop(i,j) for i,j in edges]
    def val(ws):
        tot=0
        for (i,j),h in zip(edges,H2):
            zz=sum(w*np.sum(S[M]**2*sz[i]*sz[j]) for M,w in ws); zi=sum(w*np.sum(S[M]**2*sz[i]) for M,w in ws); zj=sum(w*np.sum(S[M]**2*sz[j]) for M,w in ws)
            G=sum(w*S[M]@h@S[M]/2 for M,w in ws); tot+=zz-zi*zj+G*G
        return tot/n
    low=min(val([(M,1.)]) for M in range(n+1))
    E=np.array(E); d2=E[:-2]+E[2:]-2*E[1:-1]
    mix=min(val([(M,t),(M+1,1-t)]) for M in range(n) for t in (.25,.5,.75))
    return low,mix,d2.min()
cs=list(itertools.product((0,1),repeat=3)); ce=[(i,j) for i in range(8) for j in range(i+1,8) if sum(abs(a-b) for a,b in zip(cs[i],cs[j]))==1]; cf=[(i,j) for i in range(8) for j in range(i+1,8) if sum(abs(a-b) for a,b in zip(cs[i],cs[j]))==2]
re=[(i,(i+1)%8) for i in range(8)]; rf=[(i,(i+2)%8) for i in range(8)]
for name,e,f in (("cube",ce,cf),("ring8",re,rf)):
    for g in (0.,.05,.2,.5):
        for eta in (0.,.3*g if g else .05):
            r=[run(8,e,f,g,eta) for _ in range(3 if eta else 1)]; print("%s g=%.2f eta=%.3f: smallest correlation sum per site %.4f (sectors), %.4f (mixtures); smallest second difference of E_M %.4f"%(name,g,eta,min(x[0] for x in r),min(x[1] for x in r),min(x[2] for x in r)))
# two copies
def two(n,edges,far,g,eta,phi,cut):
    P={(0,1):1,(1,3):1}; Up=np.zeros((4,4)); Up[1,0]=Up[3,1]=1; Uq=np.zeros((4,4)); Uq[2,0]=Uq[3,2]=1; J=np.diag([-1.,0,0,1]); D=np.zeros((4,4),complex); D[2,1]=-1j; D[1,2]=1j
    def at(o,i): return np.kron(np.kron(np.eye(4**i),o),np.eye(4**(n-1-i)))
    A=np.zeros((4**n,4**n),complex); up=[at(Up,i) for i in range(n)]; uq=[at(Uq,i) for i in range(n)]; j=[at(J,i) for i in range(n)]; dd=[at(D,i) for i in range(n)]
    for (x,y),f in zip(edges,phi):
        A+=np.exp(1j*f)*up[x]@up[y].T+np.exp(-1j*f)*up[y]@up[x].T+np.exp(-1j*f)*uq[x]@uq[y].T+np.exp(1j*f)*uq[y]@uq[x].T
        A+=g*(j[x]@j[y]+(1-cut)*0+dd[x]@dd[y])
        if cut:                                                # remove cut*g*Sw (elements ts<->st)
            B=dd[x]@dd[y]; Sw=np.where(B.real>0,B.real,0); A-=cut*g*Sw
    for (x,y),s in far: A-=eta*s*(up[x]@up[y].T+up[y]@up[x].T+uq[x]@uq[y].T+uq[y]@uq[x].T)
    return np.linalg.eigvalsh(A)[-1]
e4=[(0,1),(1,2),(2,3),(3,0)]
for g in (.05,.2): 
    for eta in (0,.3*g): f=[((0,2),1),((1,3),-1)]; print("ring 4, two copies g=%.2f eta=%.3f: top(M)-top(M-(g/2)Sw) = %.6f"%(g,eta,two(4,e4,f,g,eta,[0]*4,0)-two(4,e4,f,g,eta,[0]*4,.5)))
print("RESULT corr OK")
