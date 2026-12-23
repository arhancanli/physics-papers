# Kill tests for (2.3) (T=0, also with general Hermitian W) and (L_T) (T>0) by exact diagonalisation.  floating point.
import numpy as np, itertools, resource, sys, time
import scipy.sparse as sp, scipy.sparse.linalg as sla
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def guard():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>480: print("STOP memory",m); sys.exit(1)
def basis(V,c,N):
    B=np.array([n for n in itertools.product(range(-c,c+1),repeat=V-1) if abs(N-sum(n))<=c])
    return np.column_stack([B,N-B.sum(1)])
class Sys:
    def __init__(s,V,bonds,c,N):
        s.V,s.bonds,s.c=V,bonds,c; s.B=basis(V,c,N); b=2*c+1
        key=lambda M:((M+c)*(b**np.arange(V))).sum(1)
        k=key(s.B); o=np.argsort(k); ks=k[o]; s.n2=(s.B**2).sum(1).astype(float); s.hop={}; n=len(k)
        for x in range(V):
            for y in range(V):
                if x==y: continue
                M=s.B.copy(); M[:,x]+=1; M[:,y]-=1       # u_x conj(u_y)
                ok=(M[:,x]<=c)&(M[:,y]>=-c); src=np.nonzero(ok)[0]
                dst=o[np.searchsorted(ks,key(M[ok]))]
                s.hop[x,y]=sp.csr_matrix((np.ones(len(src)),(dst,src)),shape=(n,n))
        s.n=n
    def H(s,U,J,A,W=None):
        H=sp.diags(U/2*s.n2).tocsr().astype(complex)
        for (x,y),a in zip(s.bonds,A):
            H=H-J/2*(np.exp(-1j*a)*s.hop[x,y]+np.exp(1j*a)*s.hop[y,x])
        if W is not None:                                  # -(J/2)<u,Wu>
            H=H-J/2*np.trace(W).real*sp.identity(s.n)
            for x in range(s.V):
                for y in range(s.V):
                    if x!=y and abs(W[x,y])>1e-14: H=H-J/2*W[x,y]*s.hop[y,x]   # conj(u_x) W_xy u_y
        return H
def low(H):
    if H.shape[0]<500: return np.linalg.eigvalsh(H.toarray())[0]
    return sla.eigsh(H,k=1,which='SA',tol=1e-9,return_eigenvectors=False)[0]
def Lap(V,bonds,A):
    D=np.zeros((V,V),complex)
    for (x,y),a in zip(bonds,A):
        D[x,x]+=1;D[y,y]+=1;D[x,y]-=np.exp(1j*a);D[y,x]-=np.exp(-1j*a)
    return D
def fun(D,f):
    l,v=np.linalg.eigh(D); return (v*f(np.maximum(l,0)))@v.conj().T
ring=(4,[(0,1),(1,2),(2,3),(3,0)])
tor=(8,[(x+4*z,(x+1)%4+4*z) for z in range(2) for x in range(4)]+[(x,x+4) for x in range(4)]+[(x+4,x) for x in range(4)])
tor22=(4,[(0,1),(1,0),(2,3),(3,2),(0,2),(2,0),(1,3),(3,1)])
def ratioL(S,U,J,A,W,E0,D):
    cost=np.sqrt(J*U/2)*np.linalg.svd(fun(D,np.sqrt)-fun(D-W,np.sqrt),compute_uv=False).sum()
    return (E0-low(S.H(U,J,A,W)))/cost
def randW(D,kind):
    V=len(D); q=fun(D,np.sqrt)
    if kind=='mult':
        w=rng.random(V)**rng.choice([1,3]); W=np.diag(w).astype(complex)
        qi=np.linalg.inv(q); W=W/np.linalg.eigvalsh(qi@W@qi)[-1]; return W*rng.choice([1,.999,.9,.5,.1,.01])
    if kind=='rank1':
        l,v=np.linalg.eigh(D); j=rng.integers(V); t=rng.choice([1e-3,.1,.5,.9]); return t*l[j]*np.outer(v[:,j],v[:,j].conj())
    X=rng.normal(size=(V,V))+1j*rng.normal(size=(V,V)); X=X+X.conj().T; X=X/np.abs(np.linalg.eigvalsh(X)).max()*rng.random()
    return q@X@q
def runL(name,V,bonds,c,ntry,Us=(0.05,0.3,1.,3.,8.)):
    S=Sys(V,bonds,c,0); guard(); best={}; nviol=0; S1=Sys(V,bonds,c-1,0)
    for U in Us:
        E0=low(S.H(U,1.,np.zeros(len(bonds)))); e1=low(S1.H(U,1.,np.zeros(len(bonds)))); print("  ",name,"U",U,"E(0)=%.6f, with cut-1: +%.1e"%(E0,e1-E0),flush=True)
        for i in range(ntry):
            A=rng.uniform(-np.pi,np.pi,len(bonds))*rng.choice([1,.3,.05]); D=Lap(V,bonds,A)
            for kind in ('mult','rank1','gen'):
                W=randW(D,kind); W=(W+W.conj().T)/2
                if np.linalg.eigvalsh(D-W)[0]<-1e-9: continue
                q=ratioL(S,U,1.,A,W,E0,D); nviol+=q>1+1e-6
                if q>best.get(kind,(-9,))[0]: best[kind]=(q,U)
    print("RESULT L",name,"dim",S.n,"max needed/allowed",{k:(round(v[0],4),v[1]) for k,v in best.items()},"violations",nviol,
          "| cost/1.3 violated:",max(v[0] for v in best.values())*1.3>1,flush=True); guard()
def runT(V,bonds,c,ntry):
    SS=[Sys(V,bonds,c,N) for N in range(0,3)]; mx=-9; mxc=-9; mxd=-9; nv=0; J=1.
    def gibbs(U,A,T,wantC=False):
        Z=0; e0=None; C=np.zeros((V,V),complex); data=[]
        for N,S in enumerate(SS):
            for sg in ((1,) if N==0 else (1,-1)):
                HH=S.H(U,J,[sg*a for a in A]).toarray()     # charge conjugation: N->-N is A->-A
                data.append((sg,S)+tuple(np.linalg.eigh(HH)))
        e0=min(d[2][0] for d in data)
        for sg,S,w,v in data:
            p=np.exp(-(w-e0)/T); Z+=p.sum()
            if wantC:
                rho=(v*p)@v.conj().T
                for x in range(V):
                    for y in range(V):
                        val=p.sum() if x==y else (S.hop[x,y].multiply(rho.T)).sum()   # <u_x conj u_y>
                        C[x,y]+= val if sg==1 else np.conj(val)
        return e0-T*np.log(Z),C/Z
    for U in (0.5,2.,6.):
        for T in (0.1,0.5,1.5):
            F0,_=gibbs(U,np.zeros(len(bonds)),T); r=U/(2*J); tau=T/J
            for i in range(ntry):
                A=rng.uniform(-np.pi,np.pi,len(bonds)); D=Lap(V,bonds,A); l=np.linalg.eigvalsh(D)
                if l[0]<1e-6: continue
                FA,C=gibbs(U,A,T,True)
                nst=lambda x:(tau+np.sqrt(tau**2+r*x))/x; sst=lambda x:np.sqrt(tau**2+r*x)
                Q=lambda x:x*nst(x)**2; h=lambda x:sst(x)/(tau+sst(x)); Qh=fun(D,lambda x:np.sqrt(Q(x)))
                cap=fun(D,lambda x:sst(x)/np.sqrt(Q(x)))              # W <= cap^2
                for kind in range(3):
                    if kind==0: W=np.diag(rng.random(V)).astype(complex)
                    elif kind==1: ll,vv=np.linalg.eigh(D); j=rng.integers(V); W=np.outer(vv[:,j],vv[:,j].conj())
                    else: X=rng.normal(size=(V,V))+1j*rng.normal(size=(V,V)); W=X@X.conj().T
                    ci=np.linalg.inv(cap); W=W/np.linalg.eigvalsh(ci@W@ci)[-1]*rng.choice([1,.9,.3,.01])
                    P=Qh@W@Qh; Y=fun(D,sst)-fun(fun(D,lambda x:sst(x)**2)-P,np.sqrt)
                    cost=J*np.trace(fun(D,h)@Y).real; gain=J/2*np.trace(W@C).real
                    q=(gain-(FA-F0))/cost; nv+=q>1+1e-6; mx=max(mx,q)
                    Y0=fun(D,np.sqrt)-fun(D-np.minimum(1,1)*W,np.sqrt); cost0=np.sqrt(J*U/2)*np.trace(Y0).real
                    mxc=max(mxc,(gain-(FA-F0))/cost0)
        guard()
    print("RESULT L_T ring4 T>0 max needed/allowed",round(mx,4),"violations",nv,"| control, cost of T=0 used at T>0 gives",round(mxc,3),"(should exceed 1)",flush=True)
class Free:                                                  # matrix-free version for the larger array
    def __init__(s,V,bonds,c):
        b=2*c+1; g=[np.array([0],dtype=np.int32)]; codes=np.arange(b**(V-1),dtype=np.int32); tot=np.zeros(len(codes),np.int16); m=codes.copy()
        for _ in range(V-1): tot+=(m%b-c).astype(np.int16); m//=b
        codes=codes[abs(tot)<=c]; B=np.empty((len(codes),V),np.int8); m=codes.copy()
        for x in range(V-1): B[:,x]=m%b-c; m//=b
        B[:,V-1]=-B[:,:V-1].sum(1); s.V,s.bonds,s.n=V,bonds,len(codes); s.n2=(B.astype(float)**2).sum(1); s.h={}
        for x in range(V):
            for y in range(x+1,V):                              # u_x conj(u_y)
                ok=np.nonzero((B[:,x]<c)&(B[:,y]>-c))[0]; new=codes[ok]+(b**x)-(b**y if y<V-1 else 0)
                s.h[x,y]=(ok.astype(np.int32),np.searchsorted(codes,new).astype(np.int32))
    def low(s,U,J,A,W=None):
        K=np.zeros((s.V,s.V),complex)                          # H=U/2 n^2+sum_{x<y} K_xy u_x conj u_y + h.c.
        for (x,y),a in zip(s.bonds,A):
            if x<y: K[x,y]-=J/2*np.exp(-1j*a)
            else: K[y,x]-=J/2*np.exp(1j*a)
        sh=0
        if W is not None: sh=-J/2*np.trace(W).real; K-=J/2*W.T
        def mv(v):
            v=v.ravel(); o=(U/2*s.n2+sh)*v
            for (x,y),(a,b) in s.h.items():
                k=K[x,y]
                if abs(k)>1e-14: o[b]+=k*v[a]; o[a]+=np.conj(k)*v[b]
            return o
        return sla.eigsh(sla.LinearOperator((s.n,s.n),matvec=mv,dtype=complex),k=1,which='SA',tol=1e-8,return_eigenvectors=False)[0]
def runFree(name,V,bonds,c,ntry,Us):
    S=Free(V,bonds,c); S1=Free(V,bonds,c-1) if c>1 else None; best={}; nv=0; guard()
    for U in Us:
        z=np.zeros(len(bonds)); E0=S.low(U,1.,z); print("  ",name,"cut",c,"dim",S.n,"U",U,"E(0)=%.6f"%E0,"cut-1: +%.1e"%(S1.low(U,1.,z)-E0) if S1 else "",flush=True)
        for i in range(ntry):
            A=rng.uniform(-np.pi,np.pi,len(bonds))*rng.choice([1,.3,.05]); D=Lap(V,bonds,A)
            for kind in ('mult','rank1','gen'):
                W=randW(D,kind); W=(W+W.conj().T)/2
                if np.linalg.eigvalsh(D-W)[0]<-1e-9: continue
                q=(E0-S.low(U,1.,A,W))/(np.sqrt(U/2)*np.linalg.svd(fun(D,np.sqrt)-fun(D-W,np.sqrt),compute_uv=False).sum()); nv+=q>1+1e-6
                if q>best.get(kind,(-9,))[0]: best[kind]=(float(round(q,4)),U)
            guard()
    print("RESULT L free",name,"cut",c,"max needed/allowed",best,"violations",nv,flush=True)
t=time.time(); S=Sys(*tor22,3,0); F=Free(*tor22,3); A=rng.uniform(-3,3,8); W=randW(Lap(*tor22,A),'gen'); W=(W+W.conj().T)/2
print("two codes agree to %.1e"%abs(low(S.H(1.3,1.,A,W))-F.low(1.3,1.,A,W)),flush=True)
runL("ring4",*ring,7,40); runL("2x2 torus, double bonds",*tor22,7,40)
runFree("ARTEFACT CONTROL 2x2 torus (converged run: no violation at the same U)",*tor22,1,20,(0.05,))
runT(*ring,3,3); runFree("4x2 torus",*tor,2,4,(3.,6.,12.))
print("END",round(time.time()-t,1),"s rss MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
