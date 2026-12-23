"""Test D, written for an internal check; no code shared with the other tests. Floating point; not part of the proofs.
One rotor per site on the torus 3x3 in arbitrary gauge fields (Theorem 2.8): gaps for charge 1, 2 and in the neutral sector, energy of a field, ground state energy against (4.13)."""
import numpy as np, resource, sys
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh
bad=0
def need(name,cond):
    global bad
    print(('ok      ' if cond else 'FAILED  ')+name); bad+=not cond
def kappa(L=3):
    c=np.cos(2*np.pi*np.arange(L)/L); g=(c[:,None]+c)/2; best=(0,)
    for q in np.arange(.3,.95,.0025):
        G=np.mean(1/(1-q*g))-1; v=q*np.exp(-G)/(1+G/2)
        if v>best[0]: best=(v,q,G)
    return best
n=3; V=9; site=lambda a,b:(a%n)*n+b%n
bonds=[(site(a,b),site(a+1,b)) for a in range(n) for b in range(n)]+[(site(a,b),site(a,b+1)) for a in range(n) for b in range(n)]
def basis(Q,cut):
    out=[np.zeros((1,0),np.int8)]
    st=np.zeros((1,0),np.int8)
    for x in range(V):
        st=np.concatenate([np.hstack([st,np.full((len(st),1),v,np.int8)]) for v in (-2,-1,0,1,2)]); st=st[(st.astype(int)**2).sum(1)<=cut]
    return st[st.sum(1,dtype=int)==Q]
def build(Q,cut):
    B=basis(Q,cut).astype(np.int64); p=5**np.arange(V); code=(B+2)@p; o=np.argsort(code); B=B[o]; code=code[o]; S=(B**2).sum(1); T=[]
    for x,y in bonds:
        ok=(B[:,x]<2)&(B[:,y]>-2); c2=code[ok]+p[x]-p[y]; j=np.searchsorted(code,c2); j[j==len(code)]=0; g=code[j]==c2
        T.append((j[g].astype(np.int32),np.nonzero(ok)[0][g].astype(np.int32)))
    return S,T
def H(Q,cut,U,A):
    S,T=ST[Q]; N=len(S); r=np.concatenate([t[0] for t in T]); c=np.concatenate([t[1] for t in T]); v=np.concatenate([np.full(len(t[0]),-.5*np.exp(-1j*A[b])) for b,t in enumerate(T)])
    X=sp.csr_matrix((v,(r,c)),shape=(N,N)); return X+X.conj().T+sp.diags(U/2*S.astype(float))
cut=6; ST={Q:build(Q,cut) for Q in (0,1,2)}; print("dimensions",{Q:len(ST[Q][0]) for Q in ST},"cut sum n^2 <=",cut)
rng=np.random.default_rng(11); k3,_,G3=kappa()
A_flux=np.zeros(18)
for a in range(n):
    for b in range(n):
        A_flux[9+site(a,b)]=2*np.pi/9*a
        if a==n-1: A_flux[site(a,b)]=-2*np.pi/9*n*b
fields={"0":np.zeros(18),"flux 2pi":A_flux,"twist":np.r_[np.full(9,np.pi/3),np.zeros(9)],"pi bonds":np.r_[np.full(9,np.pi),np.full(9,np.pi)]}
for i in range(3): fields[f"random{i}"]=rng.uniform(-np.pi,np.pi,18)
for U in (17.,20.,30.):
    D=U/2-4/k3; E00=None; false=0
    for nm,A in fields.items():
        w=np.sort(eigsh(H(0,cut,U,A),k=2,which='SA',tol=1e-9,return_eigenvectors=False)); c1=eigsh(H(1,cut,U,A),k=1,which='SA',tol=1e-9,return_eigenvectors=False)[0]; c2=eigsh(H(2,cut,U,A),k=1,which='SA',tol=1e-9,return_eigenvectors=False)[0]
        E00=w[0] if nm=="0" else E00; false+=c1-w[0]<U/2
        need(f"U/J={U} {nm}: charge 1 gap {c1-w[0]:.4f} >= {D:.4f}; charge 2 {c2-w[0]:.4f}, neutral {w[1]-w[0]:.4f} >= {2*D:.4f}; 0 <= E(A)-E(0) = {w[0]-E00:.2e}; -E(A) = {-w[0]:.4f} <= {9*U*G3/4:.3f}",min(c1-w[0]-D,c2-w[0]-2*D,w[1]-w[0]-2*D)>0 and w[0]>=E00-1e-9 and -w[0]<=9*U*G3/4)
    need(f"   control: gap >= U/2 is false in {false} of 7 fields",false>0)
print("memory",round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6),"MB"); print("RESULT ok" if bad==0 else "RESULT failed"); sys.exit(bad!=0)
