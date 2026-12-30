"""Exact diagonalisation used by hub.py (Table 2 of the paper): sectors with holes, the t-J ladder, lowest energies. Written separately from the other programs."""
import sys,math,time
import numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import eigsh
pc=np.array([bin(i).count('1') for i in range(1<<16)],dtype=np.int64)
def pop(a): return pc[a&65535]+pc[(a>>16)&65535]
class Sec:
    """n sites, nh holes, 2Sz=M. state = occ<<n | up, up subset of occ. |state> = product of c*_{site,spin} in order of the sites"""
    def __init__(s,n,nh,M):
        import itertools
        s.n=n; nu=(n-nh+M)//2; out=[]; assert (n-nh+M)%2==0
        ne=n-nh; pat=np.arange(1<<ne,dtype=np.int64); pat=pat[pop(pat)==nu]
        for h in itertools.combinations(range(n),nh):
            occ=(1<<n)-1; 
            for x in h: occ-=1<<x
            up=pat
            for x in h: up=((up>>x)<<(x+1))|(up&((1<<x)-1))
            out.append((occ<<n)|up)
        s.st=np.sort(np.concatenate(out)); s.occ=s.st>>n; s.up=s.st&((1<<n)-1); s.d=len(s.st)
    def ix(s,occ,up): return np.searchsorted(s.st,(occ<<s.n)|up)
def ham(s,bonds,s2=None):
    """bonds (i<j or not, t, J): -t hop + J(S.S' - 1/4) if both occupied"""
    R=[];C=[];V=[]
    for i,j,t,J in bonds:
        oi=(s.occ>>i)&1; oj=(s.occ>>j)&1; ui=(s.up>>i)&1; uj=(s.up>>j)&1
        k=np.nonzero((oi==1)&(oj==1)&(ui!=uj))[0]
        if J and len(k):
            f=s.ix(s.occ[k],s.up[k]^((1<<i)|(1<<j))); R+=[k,f];C+=[k,k];V+=[np.full(len(k),-J/2),np.full(len(k),J/2)]
        lo,hi=min(i,j),max(i,j); btw=((1<<hi)-1)&~((1<<(lo+1))-1)
        k=np.nonzero(oi!=oj)[0]
        if t and len(k):
            occ=s.occ[k]^((1<<i)|(1<<j)); a=np.where(oi[k]==1,i,j); b=i+j-a; u=(s.up[k]>>a)&1; up=(s.up[k]&~(np.int64(1)<<a))|(u<<b)
            sg=1-2*(pop(s.occ[k]&btw)&1); R.append(s.ix(occ,up));C.append(k);V.append(-t*sg)
    if not R: return sp.csr_matrix((s.d,s.d))
    return sp.csr_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(s.d,s.d))
def lad(k,tl,tp,Jl,Jp,ring=False):
    b=[(2*x,2*x+1,tp,Jp) for x in range(k)]+[(2*x+l,2*x+2+l,tl,Jl) for x in range(k-1) for l in (0,1)]
    return b+([(2*k-2+l,l,tl,Jl) for l in (0,1)] if ring else [])
def low(H,v0=None):
    if H.shape[0]<400: return float(np.linalg.eigvalsh(H.toarray())[0])
    return float(eigsh(H,k=1,which='SA',tol=1e-10,return_eigenvectors=False)[0])
def Emin(k,nh,P,ring=True):   # all spins: lowest |2Sz| contains every multiplet
    return low(ham(Sec(2*k,nh,nh%2),lad(k,*P,ring=ring)))
# ---- unpack (guesses)
