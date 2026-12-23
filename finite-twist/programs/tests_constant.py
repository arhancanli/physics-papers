# tests_constant.py: written separately from tests_energy.py. The constant that Gaussian domination NEEDS, [E(0)-lambda_min(H_A-2Re sum conj(h)D)]/|h|^2,
# maximised over (A,h). Proposition 3.1 says that it is at most 1. Controls: isotropic ferromagnet and XXZ with attraction (both not reflection positive).
import numpy as np, importlib.util, io, contextlib, os, resource
from scipy.optimize import minimize
import numpy as np, itertools, resource, sys
from scipy.optimize import minimize
rng=np.random.default_rng(20261223)
sm=np.array([[0,0],[1,0]],float); s3=np.diag([.5,-.5])
def torus(Ls):
    P=list(itertools.product(*[range(L) for L in Ls])); I={p:i for i,p in enumerate(P)}; B=[]
    for p in P:
        for m,L in enumerate(Ls):
            q=list(p); q[m]=(q[m]+1)%L; B.append((I[p],I[tuple(q)]))
    return len(P),B
def emb(M,i,n): return np.kron(np.kron(np.eye(2**i),M),np.eye(2**(n-1-i)))
class Sys:
    def __init__(s,Ls):
        s.n,s.B=torus(Ls); s.S=[emb(sm,i,s.n) for i in range(s.n)]; s.Z=[emb(s3,i,s.n) for i in range(s.n)]
        s.PP=[s.S[x].T@s.S[y] for x,y in s.B]; s.ZZ=[s.Z[x]@s.Z[y] for x,y in s.B]; s.nb=len(s.B)
    def H(s,A,h=None,eps=None,gam=1.,cov=True):
        M=np.zeros((2**s.n,)*2,complex)
        for b,(x,y) in enumerate(s.B):
            M-=np.exp(1j*A[b])*s.PP[b]
            if h is not None: M-=np.conj(h[b])*(s.S[x]-(np.exp(1j*A[b]) if cov else 1)*s.S[y])
        M=M+M.conj().T
        if h is not None: M+=gam*np.sum(np.abs(h)**2)*np.eye(2**s.n)
        if eps is not None:
            for b in range(s.nb): M+=2*eps[b]*s.ZZ[b]
        return M
    def F(s,M,beta):
        w,v=np.linalg.eigh(M)
        if beta is None: return w[0],np.outer(v[:,0],v[:,0].conj())
        p=np.exp(-beta*(w-w[0])); Z=p.sum(); return w[0]-np.log(Z)/beta,(v*(p/Z))@v.conj().T
    def obj(s,X,beta,mode,gam,cov,base,bound):
        nb=s.nb; A=X[:nb]
        if mode=='h': h=X[nb:2*nb]+1j*X[2*nb:]; eps=base
        else: h=None; eps=bound*np.sin(X[nb:])
        f,R=s.F(s.H(A,h,eps,gam,cov),beta); g=np.zeros_like(X)
        ex=lambda O:np.sum(R.T*O)   # Tr(R O)
        for b,(x,y) in enumerate(s.B):
            e=np.exp(1j*A[b]); g[b]=-2*(1j*e*ex(s.PP[b])).real
            if mode=='h':
                d=ex(s.S[x]); dy=ex(s.S[y])
                if cov: g[b]+=2*(np.conj(h[b])*1j*e*dy).real
                D=d-(e if cov else 1)*dy
                g[nb+b]=-2*D.real+2*gam*h[b].real; g[2*nb+b]=-2*D.imag+2*gam*h[b].imag
            else: g[nb+b]=2*bound*np.cos(X[nb+b])*ex(s.ZZ[b]).real
        return f,g
def attack(s,beta,mode,starts,gam=1.,cov=True,base=None,bound=1.):
    if mode=='h': f0=s.F(s.H(np.zeros(s.nb),None,base),beta)[0]
    else: f0=s.F(s.H(np.zeros(s.nb),None,np.ones(s.nb)),beta)[0]
    lo=9e9
    for k in range(starts):
        sc=[.05,.5,1.5,3][k%4]; X=rng.normal(size=s.nb*(3 if mode=='h' else 2))*sc
        r=minimize(s.obj,X,args=(beta,mode,gam,cov,base,bound),jac=True,method='L-BFGS-B',options=dict(maxiter=60)); lo=min(lo,r.fun-f0)
    return lo

rng=np.random.default_rng(4)
def ratio(s,X,base,E0,Afix):
    nb=s.nb; A=X[:nb] if Afix is None else Afix; h=X[-2*nb:-nb]+1j*X[-nb:]; f,g=s.obj(np.concatenate([A,h.real,h.imag]),None,'h',0.,True,base,1.); q=np.sum(abs(h)**2)
    G=-g/q; G[nb:2*nb]-=(E0-f)/q**2*2*h.real; G[2*nb:]-=(E0-f)/q**2*2*h.imag
    return -(E0-f)/q,-(G if Afix is None else G[nb:])
for Ls,ns in (((4,),24),((6,),16),((2,2),24),((4,2),6),((2,2,2),5)):
    s=Sys(Ls); o=[]
    for base,fix in ((None,0),(None,1),(-np.ones(s.nb),0),(-.5*np.ones(s.nb),0),(np.ones(s.nb),0)):
        E0=s.F(s.H(np.zeros(s.nb),None,base),None)[0]; best=-9
        for k in range(ns):
            Afix=rng.uniform(-3.14,3.14,s.nb)*[.1,.5,1][k%3] if fix else None; sc=[.03,.3,1,3][k%4]
            h=rng.normal(size=2*s.nb)*sc; X=h if fix else np.concatenate([rng.normal(size=s.nb)*sc,h])
            r=minimize(lambda x:ratio(s,x,base,E0,Afix),X,jac=True,method='L-BFGS-B',options=dict(maxiter=80)); best=max(best,-r.fun)
        o.append(round(best,4))
    print(Ls,'largest needed constant: XY all (A,h) %.4f | XY, A fixed random %.4f | isotropic ferromagnet %.4f | XXZ eps=-1/2 %.4f | isotropic antiferromagnet %.4f'%tuple(o),flush=True)
print('RESULT tests_constant done rss MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//10**6)
