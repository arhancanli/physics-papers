# shared by the programs one_*.py only: charge basis, hopping matrices, memory stop
import resource,sys,time,itertools
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
def mem(limit=600):
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
    if m>limit: print("MEMORY STOP",m); sys.exit(3)
    return m
def basis(ns,cut,Q):
    "all charge configurations |n|<=cut with sum Q, as codes in base 2cut+1, sorted"
    b=2*cut+1; codes=np.zeros(1,np.int64); s=np.zeros(1,np.int64)
    for i in range(ns):
        left=(ns-1-i)*cut
        c=(codes[:,None]+np.arange(b)[None,:]*b**i).ravel(); t=(s[:,None]+np.arange(-cut,cut+1)[None,:]).ravel()
        k=np.abs(t-Q)<=left; codes,s=c[k],t[k]
    return np.sort(codes)
def hop(codes,cut,x,y):
    "matrix of u_x conj(u_y): n_x+1, n_y-1"
    b=2*cut+1; nx=(codes//b**x)%b; ny=(codes//b**y)%b
    ok=(nx<b-1)&(ny>0); new=codes[ok]+b**x-b**y; row=np.searchsorted(codes,new)
    return sp.csr_matrix((np.ones(ok.sum()),(row,np.nonzero(ok)[0])),shape=(len(codes),)*2)
def charge2(codes,cut,ns):
    b=2*cut+1; return sum((((codes//b**x)%b)-cut)**2 for x in range(ns)).astype(float)
def e0(H):
    v=np.random.default_rng(1).normal(size=H.shape[0])
    return sla.eigsh(H,k=1,which='SA',v0=v,tol=1e-10)[0][0]
