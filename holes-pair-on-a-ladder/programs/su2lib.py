"""Spin-1/2 chains of n spins in the path basis (Young orthogonal form): block S has the paths 0=s0,s1,...,sn=2S.
All spins doubled (integers). perm matrices, embedding of operators on the first m spins, partial traces."""
import numpy as np
from functools import lru_cache
@lru_cache(None)
def paths(n,S):
    if n==0: return [()] if S==0 else []
    out=[]
    for a in (S-1,S+1):
        if a>=0 and a<=n-1: out+= [p+(S,) for p in paths(n-1,a)]
    return sorted(out)
@lru_cache(None)
def pidx(n,S): return {p:i for i,p in enumerate(paths(n,S))}
def spins(n): return [S for S in range(n%2,n+1,2)]
@lru_cache(None)
def adj(n,S,i):
    """transposition of spins i,i+1 (0-based) in block S"""
    P=paths(n,S); ix=pidx(n,S); M=np.zeros((len(P),len(P)))
    for k,p in enumerate(P):
        q=(0,)+p; a,b,c=q[i],q[i+1],q[i+2]
        if a!=c: M[k,k]=1.0; continue
        d=a+1.0   # 2a+1 with a doubled
        if a==0: M[k,k]=-1.0; continue
        if b==a+1:
            M[k,k]=-1/d; r=p[:i]+(a-1,)+p[i+1:]; j=ix[r]; M[j,k]=M[k,j]=np.sqrt(1-1/d**2)
        else: M[k,k]=1/d
    return M
def swap(n,S,i,j):
    """cached only for small blocks (memory)"""
    return _swapc(n,S,i,j) if len(paths(n,S))<=100 else _swap(n,S,i,j)
def left(n,S,i,M):
    """adj(n,S,i) @ M without building the matrix"""
    d,c,t=_sp(n,S,i); return d[:,None]*M+c[:,None]*M[t]
@lru_cache(None)
def _sp(n,S,i):
    P=paths(n,S); ix=pidx(n,S); f=len(P); d=np.ones(f); c=np.zeros(f); t=np.arange(f)
    for k,p in enumerate(P):
        a=p[i-1] if i else 0
        if a!=p[i+1]: continue
        r=1/(a+1.0); d[k]=-r if p[i]==a+1 else r
        if a>0: t[k]=ix[p[:i]+(2*a-p[i],)+p[i+1:]]; c[k]=np.sqrt(1-r*r)
    return d,c,t
def word(n,S,w,M):
    for i in w: M=left(n,S,i,M)
    return M
@lru_cache(None)
def _swapc(n,S,i,j): return _swap(n,S,i,j)
def _swap(n,S,i,j):
    if i>j: i,j=j,i
    w=list(range(i,j)); return word(n,S,w+w[-2::-1],np.eye(len(paths(n,S))))
def _oldswap(n,S,i,j):
    if i>j: i,j=j,i
    if j==i+1: return adj(n,S,i)
    A=adj(n,S,j-1); return A@swap(n,S,i,j-1)@A
def cyc(n,S,p,q):
    """unitary C: takes the spin standing at place p and puts it at place q (others keep their order)"""
    return word(n,S,range(p,q) if p<q else range(p-1,q-1,-1),np.eye(len(paths(n,S))))
@lru_cache(None)
def groups(n,S,m):
    """[(S', index array)] : for every suffix after m spins the positions of the paths, prefix in canonical order"""
    ix=pidx(n,S); d={}
    for p in paths(n,S): d.setdefault((p[m-1] if m else 0,p[m:]),0)
    out=[]
    for (Sp,suf) in sorted(d): out.append((Sp,np.array([ix[pr+suf] for pr in paths(m,Sp)])))
    return out
