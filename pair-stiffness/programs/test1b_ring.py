"""Test 1b. Rings of attractive sites, |U|=2, each site a block with kernel {empty, double}.
(1) E(phi)-E(0) for a twist phi of the pair phase, 0 <= phi <= 4 pi, in units of 2 lambda^2/|U|.
(2) The operator inequality of Theorem 5.4 in the classical normalisation: the lowest eigenvalue of
    H_A - 2 g Re sum conj(h)(D_B - e^{iA} D_B') + g|h|^2 - E(0), minimised over A and h, for g = factor * 2 lambda^2/|U|.
    It must not be negative for factors up to 1; it is negative at the factors 2 and 4 (control)."""
import sys, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
from scipy.optimize import minimize
rng=np.random.default_rng(5)
def ops(n):
    a=sp.csr_matrix([[0,1.],[0,0]]); z=sp.diags([1.,-1.]); out=[]
    for i in range(n):
        m=sp.identity(1)
        for j in range(n): m=sp.kron(m, z if j<i else a if j==i else sp.identity(2),format='csr')
        out.append(m)
    return out
def build(L,U,f):
    dim=f[0].shape[0]; c=lambda B,s:f[2*B+s]; H=sp.csr_matrix((dim,dim)); T=[]
    for B in range(L):
        N=c(B,0).T@c(B,0)+c(B,1).T@c(B,1)-sp.identity(dim); H=H-U/2*(N@N-sp.identity(dim))
        s=(-1)**(L//2-1) if B==L-1 else 1
        T.append(s*sum(c(B,g).T@c((B+1)%L,g) for g in (0,1)))
    return H.tocsr(),T,[f[2*B+1]@f[2*B] for B in range(L)]
def HA(K,T,lam,A):
    H=K.astype(complex)
    for t,a in zip(T,A):
        x=np.exp(1j*a/2)*t; H=H-lam*(x+x.conj().T)
    return H
def e0(H): return np.linalg.eigvalsh(H.toarray())[0] if H.shape[0]<=256 else sla.eigsh(H,k=1,which='SA',return_eigenvectors=False)[0]
ok=True
for L in (4,6):
    f=ops(2*L); K,T,D=build(L,2.0,f)
    for lam in (.1,.3):
        E=np.array([e0(HA(K,T,lam,[p/L]*L)) for p in np.linspace(0,4*np.pi,17)])
        print(f"L={L} |U|=2 lam={lam}: (E(phi)-E(0))/(2lam^2/|U|), phi=0..4pi step pi/4:",np.round((E-E[0])/lam**2,4),flush=True); ok=ok and (E-E[0]).min()>-1e-8
L=4; f=ops(8); K,T,D=build(L,2.0,f)
for lam in (.05,.2,.6):
    E00=e0(HA(K,T,lam,[0]*L)); gcl=lam**2           # classical stiffness constant 2 lam^2/|U|, |U|=2
    def F(x,g):
        A=x[:L]; h=x[L:2*L]+1j*x[2*L:]; H=HA(K,T,lam,A)
        for B in range(L):
            t=np.conj(h[B])*(D[B]-np.exp(1j*A[B])*D[(B+1)%L]); H=H-g*(t+t.conj().T)
        return (e0(H)+g*(abs(h)**2).sum()-E00)/gcl
    out={}
    for fac in (.25,.5,1.,2.,4.):
        best=9
        for st in range(4):
            x0=np.concatenate([rng.normal(size=L)*(.0 if st%2 else 1.),rng.normal(size=2*L)*.6])
            r=minimize(F,x0,args=(fac*gcl,),method='L-BFGS-B',options=dict(maxiter=60,maxfun=1500)); best=min(best,r.fun)
        out[fac]=round(float(best),5)
    print(f"lam={lam}: min F/g_cl at g/g_cl:",out,flush=True); ok=ok and min(out[.25],out[.5],out[1.])>-1e-5 and out[2.]<-1 and out[4.]<-1
print("RESULT "+("ok" if ok else "FAILED")); sys.exit(0 if ok else 1)
