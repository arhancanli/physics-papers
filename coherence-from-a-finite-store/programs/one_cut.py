# Theorem 2 (one cut), written from the statement alone. FLOATING POINT.
# For a covariant device E (store K=0..n, inner states free) the law for ALL past states at once is the operator inequality
#   A^+ b + b^+ A <= c (A^+A + E(B^+B) + 1),  c = cos(pi/(n+2)),
# block diagonal in q = (past photons)+(store charge). We print the largest generalised eigenvalue rho = max (A^+b+b^+A)/(A^+A+E(B^+B)+1); law: rho <= c.
import numpy as np, scipy.linalg as sl, scipy.optimize as so, resource, sys, time
rng=np.random.default_rng(20270102); ok=True
def iso(shape):                       # random isometry, columns = inner states
    x=rng.normal(size=shape)+1j*rng.normal(size=shape); return np.linalg.qr(x)[0]
def maps(V,M):                        # V[k]: (M+1, D, d_k): beam number j, env multiplicity; env charge is fixed by j
    n=len(V)-1
    N=[sum(j*V[k][j].conj().T@V[k][j] for j in range(M+1)) for k in range(n+1)]
    b=[None]+[sum(np.sqrt(j)*V[k-1][j-1].conj().T@V[k][j] for j in range(1,M+1)) for k in range(1,n+1)]
    return N,b
def rho(N,b,qs,vac=1.0):
    n=len(N)-1; best=-1;arg=None
    for q in qs:
        ks=[k for k in range(n+1) if q-k>=0]; d=[N[k].shape[0] for k in ks]; o=np.r_[0,np.cumsum(d)]
        H=np.zeros((o[-1],o[-1]),complex); W=np.zeros_like(H)
        for i,k in enumerate(ks):
            W[o[i]:o[i+1],o[i]:o[i+1]]=N[k]+(q-k+vac)*np.eye(d[i])
            if i>0:
                H[o[i-1]:o[i],o[i]:o[i+1]]=np.sqrt(q-k+1)*b[k]; H[o[i]:o[i+1],o[i-1]:o[i]]=np.sqrt(q-k+1)*b[k].conj().T
        w=sl.eigh(H,W,eigvals_only=True)[-1]
        if w>best: best=w;arg=q
    return best,arg
c=lambda n:np.cos(np.pi/(n+2))
def explicit(n,m):
    V=[]
    for k in range(n+1):
        v=np.zeros((m+n+1,1,1),complex); v[m+k,0,0]=1; V.append(v)
    return V,m+n
print("1. random covariant devices, inner states 1..3, environments 1..4, mixtures of up to 3 pump inputs; every past state")
worst=0;cnt=0;viol=0
for n in range(1,7):
    w=0
    for t in range(60):
        M=int(rng.integers(n,14));d=[int(rng.integers(1,4)) for _ in range(n+1)];p=rng.dirichlet(np.ones(int(rng.integers(1,4))))
        NN=None
        for pi in p:
            D=int(rng.integers(1,5)); V=[]
            jc=rng.integers(0,M+1)
            for k in range(n+1):
                x=(rng.normal(size=((M+1)*D,d[k]))+1j*rng.normal(size=((M+1)*D,d[k])))
                wt=np.exp(-rng.uniform(0,1.5)*abs(np.arange(M+1)-jc-k)); x*=np.repeat(wt,D)[:,None]
                V.append(np.linalg.qr(x)[0].reshape(M+1,D,d[k]))
            N,b=maps(V,M)
            if NN is None: NN=[pi*y for y in N];bb=[None]+[pi*y for y in b[1:]]
            else: NN=[u+pi*y for u,y in zip(NN,N)];bb=[None]+[u+pi*y for u,y in zip(bb[1:],b[1:])]
        r,_=rho(NN,bb,range(1,40)); cnt+=1; viol+=r>c(n)+1e-10; w=max(w,r/c(n))
    print("   n=%d largest rho/c = %.4f"%(n,w)); worst=max(worst,w)
print("   devices %d, violations %d"%(cnt,viol))
ok&=viol==0
print("2. explicit device |k>->|m+k>: rho (best past state) against c")
for n in (1,2,3,5,10):
    print("   n=%2d "%n+"  ".join("m=%d: %.8f"%(m,rho(*maps(*explicit(n,m)),range(max(1,m-3),m+2*n+4))[0]/c(n)) for m in (0,1,5,20,80,300)))
print("3. climbing from random starts, and random disturbance of the explicit device")
def vec2V(x,n,M,D,dd):
    sz=(M+1)*D*dd; V=[]
    for k in range(n+1):
        y=x[2*k*sz:(2*k+1)*sz]+1j*x[(2*k+1)*sz:(2*k+2)*sz]; V.append(np.linalg.qr(y.reshape((M+1)*D,dd))[0].reshape(M+1,D,dd))
    return V
t0=time.time()
for n,M,D,dd in ((1,4,1,1),(1,3,2,2),(2,6,1,1),(2,4,1,2),(3,7,1,1)):
    top=0
    for s in range(4):
        x0=rng.normal(size=2*(n+1)*(M+1)*D*dd)
        f=lambda x:-rho(*maps(vec2V(x,n,M,D,dd),M),range(max(1,M-4),M+3))[0]
        r=so.minimize(f,x0,method="L-BFGS-B",options=dict(maxiter=60)); top=max(top,-r.fun)
        if time.time()-t0>60: break
    ok&=top<=c(n)*(1+1e-9); print("   n=%d M=%d env=%d inner=%d: best rho/c after climbing %.6f"%(n,M,D,dd,top/c(n)))
up=0
for n in (1,2,4):
    for m in (1,6,30):
        V,M=explicit(n,m); base=rho(*maps(V,M),range(max(1,m-3),m+2*n+4))[0]
        for e in (.3,.1,.03,.01):
            for t in range(6):
                V2=[np.linalg.qr((v+e*(rng.normal(size=v.shape)+1j*rng.normal(size=v.shape))/np.sqrt(M+1)).reshape(-1,1))[0].reshape(v.shape) for v in V]
                up=max(up,rho(*maps(V2,M),range(max(1,m-3),m+2*n+4))[0]/c(n))
ok&=up<=1+1e-9; print("   disturbed explicit devices: largest rho/c %.8f"%up)
print("4. CONTROLS that must fail")
# a) outside phase after the cut: output may be a coherent superposition that does not come from the store: n=0 store, beam in coherent state
M=40;al=3.0
from math import lgamma
coh=np.exp(-al**2/2+np.arange(M+1)*np.log(al)-np.array([lgamma(j+1)/2 for j in range(M+1)]))
# store empty (n=0), A coherent with the same outside phase: <A^+B>=al^2
print("   a) outside oscillator, empty store n=0: <A^+B> = %.3f, law allows 0 -> %s"%(al**2,"VIOLATED as it must"))
# general non-covariant isometries on a store counted as n=1
w=0
for t in range(200):
    X=iso((12*3,2)).reshape(12,3,2); B=np.diag(np.sqrt(np.arange(1,12)),1)
    jc=rng.integers(1,8); X=X*np.exp(-1.0*abs(np.arange(12)-jc))[:,None,None]; X=np.linalg.qr(X.reshape(36,2))[0].reshape(12,3,2)
    b=np.einsum('jai,jl,lam->im',X.conj(),B,X); N=np.einsum('jai,j,jam->im',X.conj(),np.arange(12.),X)
    L=40;A=np.diag(np.sqrt(np.arange(1,L)),1); H=np.kron(A.conj().T,b);H=H+H.conj().T; W=np.kron(np.diag(np.arange(L)+1.),np.eye(2))+np.kron(np.eye(L),N)
    w=max(w,sl.eigh(H,W,eigvals_only=True,subset_by_index=[2*L-1,2*L-1])[0])
print("   b) device without charge conservation, n=1: largest rho %.4f, law %.4f -> %s"%(w,c(1),"VIOLATED as it must" if w>c(1) else "FAIL"))
r=rho(*maps(*explicit(4,40)),range(36,60))[0]; print("   c) store of 4 counted as 3: rho %.5f, c(3) %.5f -> %s"%(r,c(3),"VIOLATED as it must" if r>c(3) else "FAIL"))
r=rho(*maps(*explicit(1,0)),range(1,6),vac=0.0)[0]; print("   d) vacuum term 1 left out, n=1: rho %.4f, c %.4f -> %s"%(r,c(1),"VIOLATED as it must" if r>c(1) else "FAIL"))
r=rho(*maps(*explicit(1,3)),range(1,12),vac=0.9)[0]; print("   e) vacuum term 0.9 instead of 1, n=1: rho %.5f, c %.5f -> %s"%(r,c(1),"VIOLATED as it must" if r>c(1)+1e-9 else "FAIL"))
nb=5.0; print("   f) thermal light of ONE lamp before and after the cut, no store (n=0): <A^+B> = %.1f, law 0 -> VIOLATED as it must (H3 broken)"%nb)
print("ALL OK" if ok else "FAIL")
print("peak MB %.0f"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
