# J_0 and Dl for any block: sites n, hopping matrix T (H = -sum T c*c), on-site -U(n-1/2)(n-1/2), contact orbital v. Kernel: electron numbers n-1, n+1 (n odd).
import numpy as np, itertools, resource
def block(T,U,v):
    T=np.array(T,float); n=len(v); v=np.array(v,float)
    B={k:[sum(1<<i for i in c) for c in itertools.combinations(range(n),k)] for k in range(n+1)}; I={k:{b:i for i,b in enumerate(B[k])} for k in B}
    par=lambda b,x:(-1)**bin(b&((1<<x)-1)).count('1')
    def h1(k):
        H=np.zeros((len(B[k]),)*2)
        for j,b in enumerate(B[k]):
            for y in range(n):
                if b>>y&1:
                    for x in range(n):
                        if not (b^(1<<y))>>x&1 and T[x,y]: H[I[k][b^(1<<y)|1<<x],j]-=par(b,y)*par(b^(1<<y),x)*T[x,y]
        return H
    def ann(k):
        A=np.zeros((len(B[k-1]),len(B[k])))
        for j,b in enumerate(B[k]):
            for x in range(n):
                if b>>x&1: A[I[k-1][b^(1<<x)],j]+=v[x]*par(b,x)
        return A
    K={}
    for u in range(n+1):
        for d in range(n+1):
            H=np.kron(h1(u),np.eye(len(B[d])))+np.kron(np.eye(len(B[u])),h1(d))-U*np.diag([sum(((a>>x&1)-.5)*((b>>x&1)-.5) for x in range(n)) for a in B[u] for b in B[d]])
            K[u,d]=np.linalg.eigh(H)
    lo,hi=(n-1)//2,(n+1)//2; e0=K[hi,hi][0][0]; lev=np.sort(np.concatenate([w for w,_ in K.values()]))-e0
    fp=K[hi,hi][1][:,0].reshape(len(B[hi]),-1); fm=K[lo,lo][1][:,0].reshape(len(B[lo]),-1); sp=lambda k:(K[k][0]-e0,K[k][1])
    w,V=sp((lo,hi)); r=(V.T@((-1)**lo*(fm@ann(hi))).ravel())*(V.T@(ann(hi)@fp).ravel()); I2=lambda p,wp,q,wq:p@(1/(wp[:,None]+wq[None]))@q
    J0=4*I2(r,w,r,w); m1p=(V.T@(ann(hi)@fp).ravel())**2; w2,V2=sp((hi,lo)); m2m=(V2.T@(ann(hi).T@fm).ravel())**2
    if lo>0: w1,V1=sp((lo-1,lo)); m1m=(V1.T@(ann(lo)@fm).ravel())**2
    else: w1,m1m=np.ones(1),np.zeros(1)
    if hi<n: w3,V3=sp((hi+1,hi)); m2p=(V3.T@(ann(hi+1).T@fp).ravel())**2
    else: w3,m2p=np.ones(1),np.zeros(1)
    Z=lambda p,wp,m,wm:.25*(I2(p,wp,p,wp)+I2(m,wm,m,wm)-2*I2(p,wp,m,wm))
    return J0,4*2*(Z(m1p,w,m1m,w1)+Z(m2p,w3,m2m,w2))/J0,lev[1],lev[2],r.sum()
if __name__=="__main__":
    print("one orbital U=1:",np.round(block([[0]],1.,[1]),5),"(J0=4, Dl=1)")
    tp=.365; T=np.zeros((5,5))
    for x,y,a in ((0,1,1),(0,3,1),(1,3,tp),(0,2,-1),(0,4,-1),(2,4,-tp)): T[x,y]=T[y,x]=a
    print("pair-stiffness main example:",np.round(block(T,-1.2,[1,.5,.5,.5,.5]),5),"repulsive U=6/5 there; expected J0=17.6317 Dl=0.97714 gap>=0.0079")
    T3=[[0,1,-1],[1,0,0],[-1,0,0]]
    for al in (1,2,3):
        for U in (1.,2.,4.,8.,20.,60.): 
            J,D,l1,l2,r=block(T3,U,[al,1,1]); print(f"three orbitals, contact ({al},1,1), U/t={U:5.1f}: J0*U={J*U:9.4f} Dl={D:.5f} second level {l1:.1e} gap {l2:.4f} overlap {abs(r):.4f}")
    print("limit U->inf by hand: overlap (4+al^2)/3, Dl=((4-al^2)/(4+al^2))^2, J0*U = 4*overlap^2; MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
    print("RESULT done")
