"""NOT part of the proof.  Second-order model: grains = spins S=p/2 with energy lam^2[(1+v)S3^2+(p-1)(a/|X|)S3], link = eps^2 h_xy with b_x -> S^-/p, n_x -> 1/2+S3/p.
Two grains and a path of three (Proposition on one link); unit |X|=1, numbers of U=1, double precision."""
import numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import eigsh
X=27.22482; v=.985908; e44,e22,e24=-1.286256/X,-.492193/X,-27.730378/X; a=(e22-e44)/2; V=2*v
def ops(p,W):
    s0=round(-(p-1)*a/(2*(1+v)) - .5*(p%2)) + .5*(p%2); m=np.arange(-W,W+1)+s0; m=m[abs(m)<=p/2]
    up=np.sqrt(np.maximum((p/2-m[:-1])*(p/2+m[:-1]+1),0)); Sp=sp.diags(up,-1,shape=(len(m),)*2)   # raises S3
    return m,Sp.tocsr(),sp.diags((1+v)*m**2+(p-1)*a*m)
def tree(ps,lam2,eps2,W):
    O=[ops(p,W) for p in ps]; d=[len(o[0]) for o in O]; I=[sp.identity(k) for k in d]
    def at(M,i): 
        R=sp.identity(1)
        for j in range(len(ps)): R=sp.kron(R,M if j==i else I[j],format='csr')
        return R
    H=sum(lam2[i]*at(O[i][2],i) for i in range(len(ps))); Sp=[at(O[i][1],i)/ps[i] for i in range(len(ps))]; n=[at(sp.diags(.5+O[i][0]/ps[i]),i) for i in range(len(ps))]
    for i in range(len(ps)-1):
        hop=Sp[i]@Sp[i+1].T; H=H+eps2[i]*((e24-e44)*(n[i]+n[i+1])+V*n[i]@n[i+1]-(hop+hop.T))
    w,u=eigsh(H.tocsr(),k=1,which='SA',ncv=60,maxiter=20000); u=u[:,0]
    return [1-4*(u@(Sp[i]@(Sp[j].T@u))) for i,j in [(i,j) for i in range(len(ps)) for j in range(i+1,len(ps))]]
print("two grains p'=400 (lam'=1), p=2000 (lam^2=.02):  A, 1-Re<a* a'>, times sqrt(A)")
for A in (4,16,64,256): x=tree([400,2000],[1,.02],[A],min(40,int(6+4*A**.5)))[0]; print("  %4d  %.5f  %.3f"%(A,x,x*A**.5))
print("three grains p=100,400,2000, lam^2=1,.05,.002, links A=25: 1-<a_i a_j> pairs 01,02,12",np.round(tree([100,400,2000],[1,.05,.002],[25,25*.05],14),4))
# control: link energy below the charging energy
print("control A=.05 (link below charging energy):",np.round(tree([400,2000],[1,1],[.05],6),3)); print("RESULT grains done")
