# 4x2 sites, electrons, one orbital: E(uniform field) - E(0) with and without the pi-flux signs of the crystal; works in sectors (N_up,N_dn), small memory. 
import numpy as np, itertools, scipy.sparse as sp, scipy.sparse.linalg as sl, resource
rng=np.random.default_rng(11); n=8; ix=lambda x,y:(x%4)*2+y%2
def bonds(flux): return [b for x in range(4) for y in range(2) for b in ((ix(x,y),ix(x+1,y),-1 if x==3 and flux else 1),(ix(x,y),ix(x,y+1),(-1)**x if flux else 1))]
B=[[sum(1<<i for i in c) for c in itertools.combinations(range(n),k)] for k in range(n+1)]; I=[{b:i for i,b in enumerate(q)} for q in B]; occ=[np.array([[b>>x&1 for x in range(n)] for b in q])-.5 for q in B]
def hop(k,x,y):   # c*_x c_y
    r=[];c=[];d=[]; p=lambda b,z:(-1)**bin(b&((1<<z)-1)).count('1')
    for j,b in enumerate(B[k]):
        if b>>y&1 and not (b^(1<<y))>>x&1: r.append(I[k][b^(1<<y)|1<<x]);c.append(j);d.append(p(b,y)*p(b^(1<<y),x))
    return sp.csr_matrix((np.array(d,complex),(r,c)),shape=(len(B[k]),)*2)
HO=[{(x,y):hop(k,x,y) for x,y,_ in bonds(True)} for k in range(n+1)]
def E(a,t,J,U,V,flux=True):
    best=9e9
    for u in range(n+1):
        for d in range(u+1):
            if u+d<4 or u+d>12: continue                      # few or many electrons: checked once, never lowest here
            Iu,Id=sp.identity(len(B[u])),sp.identity(len(B[d])); N=(occ[u][:,None,:]+occ[d][None,:,:]).reshape(-1,n); S=(occ[u][:,None,:]*occ[d][None,:,:]).reshape(-1,n)
            H=sp.diags(-U*S.sum(1)+V*sum(N[:,x]*N[:,y] for x,y,_ in bonds(flux))).astype(complex).tocsr()
            for (x,y,s),q in zip(bonds(flux),a):
                hu,hd=HO[u][x,y],HO[d][x,y]; T=(sp.kron(hu,Id)+sp.kron(Iu,hd))*(-t*s*np.exp(1j*q))-J*np.exp(2j*q)*sp.kron(hu,hd); H=H+T+T.conj().T
            e=np.linalg.eigvalsh(H.toarray())[0] if H.shape[0]<400 else sl.eigsh(H.tocsr(),k=1,which='SA',tol=1e-9)[0][0]; best=min(best,e)
    return best
def uni(k): return [v for x in range(4) for y in range(2) for v in ((-2*np.pi*k/8*4*y if x==3 else 0.),2*np.pi*k/8*x)]
for c in ((1.,0.,4.,0.),(1.,0.,12.,0.),(.3,1.,3.,.2)):
    for fl in (True,False):
        e0=E(uni(0),*c,fl); print("t,J,U,V =",c,"crystal pi flux" if fl else "all signs +     ",np.round([E(uni(k),*c,fl)-e0 for k in range(5)],5),flush=True)
print("RESULT done, MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
