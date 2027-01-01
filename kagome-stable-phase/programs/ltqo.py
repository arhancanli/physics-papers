# floating point. Cylinders of circumference c (up triangles), 2n+1 chains, observable on the middle chain.
# (1) sup and inf of <O> over ALL boundary vectors (entangled with anything outside) inside one sector (parity p, flux theta)
# (2) comparison constant C(n): largest ratio <v|E^n(xx*)|v>/<v|E^n(x'x'*)|v> over x,x' of one parity and all v
import numpy as np, itertools, sys, resource, scipy.linalg as sl
eps=np.array([[0,1.],[-1,0]])/np.sqrt(2)
T=np.zeros((3,3,3)); T[0,0,0]=1; T[1:,1:,0]=eps; T[0,1:,1:]=eps; T[1:,0,1:]=eps.T
def chk():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>290: print('STOP memory',m); sys.exit(76)
def glue(model):
    if model=='kagome':
        g=np.zeros((2,3,3))
        for s in (0,1): g[s,0,s+1]=g[s,s+1,0]=1
    elif model=='star':      # two spins per long bond: singlet there, or both used in their own triangles
        g=np.zeros((4,3,3))
        for s in (0,1):
            for t in (0,1): g[2*s+t,0,0]=eps[s,t]; g[2*s+t,s+1,t+1]=1
    return g
def layer(model,c,theta):
    g=glue(model); q=g.shape[0]
    # chain ring: U_0 -x0- D_0 -x1- U_1 ... ; U: (left,right,apex up) , D: (left,apex down,right), both anticlockwise
    M=None; sg=np.diag([1,-1.,-1]) if theta else np.eye(3)
    for i in range(c):
        ga=np.einsum('sab->sab',g)
        UD=np.einsum('lma,smn,nbr->lsabr',T,ga,T)          # left own label l of U_i, spin, apex up a, apex down b, right own label r of D_i
        gg=g if i<c-1 else np.einsum('srk,rj->sjk',g,sg)
        X=np.einsum('lsabr,trk->lstabk',UD,gg)               # k = own left label of next U
        d=X.shape; X=X.reshape(3,q*q,3,3,3)
        if M is None: M=X
        elif i==c-1: M=np.einsum('lSABm,msabl->sSaAbB',M,X[...,:],optimize=False) if False else sum(np.einsum('SABm,msab->SsAaBb',M[l],X[...,l]) for l in range(3)); d=M.shape; M=M.reshape(d[0]*d[1],d[2]*d[3],d[4]*d[5]); chk()
        else:
            M=np.einsum('lSABm,msabk->lSsAaBbk',M,X); d=M.shape; M=M.reshape(3,d[1]*d[2],d[3]*d[4],d[5]*d[6],3)
    M=M.transpose(0,2,1)                                     # spins, apex down labels, apex up labels
    G=g
    for i in range(c-1): G=np.einsum('sab,tcd->stacbd',G,g).reshape(G.shape[0]*q,G.shape[1]*3,G.shape[2]*3)
    return M,G,q
def par(c): return np.array([sum(x!=0 for x in l)%2 for l in itertools.product(range(3),repeat=c)])
def obs(model,q,c,O):         # operator on the spins of steps x0,x1 (first spin of each step for the star), rest identity
    P=np.zeros((4,4)); v=eps.reshape(4); P=np.outer(v,v) if O=='singlet' else np.diag([.25,-.25,-.25,.25])
    if q==4: P=np.einsum('abcd,xy->axbcyd',P.reshape(2,2,2,2),np.eye(2)); P=np.einsum('axbcyd,zw->axbzcydw',P,np.eye(2)).reshape(16,16)
    return P
def twosided(model,c,nmax):
    N=3**c; pr=par(c); mid={}
    for th in (0,1):
        M,G,q=layer(model,c,th)
        K=np.einsum('tab,sbc->tsac',G,M).reshape(-1,N,N) if q**(3*c)*N*N<6e6 else None
        def sup(A,B):  # X -> sum A^T X B as matrix (in pairs) -> (out pairs)
            return np.einsum('sab,scd->acbd',A,B,optimize=True).reshape(N*N,N*N)
        SG=sup(G,G); SM=sup(M,M); E=SG@SM
        for O in ('singlet','SzSz'):
            P=obs(model,q,c,O); m=M.reshape(q*q,-1,N,N); mo=np.einsum('ij,jrab->irab',P,m).reshape(M.shape)
            SO=SG@sup(M,mo)
            L=np.eye(N*N); 
            for n in range(0,nmax+1):
                res=[]
                Lr=L@SG                                      # layers above the middle chain, then the glue to the outside labels
                R=(L@E@Lr).reshape(N,N,N,N).transpose(0,2,1,3).reshape(N*N,N*N); RO=(L@SO@Lr).reshape(N,N,N,N).transpose(0,2,1,3).reshape(N*N,N*N)
                for p in (0,1):
                    idx=[i for i in range(N*N) if pr[i//N]==p and R[i,i]>1e-14*R.diagonal().max()]
                    A=R[np.ix_(idx,idx)]; B=RO[np.ix_(idx,idx)]; dd=1/np.sqrt(A.diagonal()); A=A*np.outer(dd,dd); B=B*np.outer(dd,dd)
                    w,U=np.linalg.eigh((A+A.T)/2); k=w>1e-9; W=U[:,k]/np.sqrt(w[k]); e=np.linalg.eigvalsh(W.T@(B+B.T)/2@W); res+= [e[0],e[-1]]
                    mid[(O,n,p,th)]=(e[0]+e[-1])/2,e[-1]-e[0]
                print(f"{model} c={c} theta={th} {O:7s} n={n}: parity 0 [{res[0]:+.9f},{res[1]:+.9f}] spread {res[1]-res[0]:.2e} ; parity 1 [{res[2]:+.9f},{res[3]:+.9f}] spread {res[3]-res[2]:.2e}",flush=True)
                L=L@E; L/=abs(L).max()
    for O in ('singlet','SzSz'):
        v=[mid[(O,nmax,p,th)][0] for p in (0,1) for th in (0,1)]; print(f"{model} c={c} {O}: middle values of the four sectors (p,theta)=00,01,10,11:",np.round(v,7),"largest difference",f"{max(v)-min(v):.2e}")
def constant(model,c,nmax,seed=1,theta=0):
    # C(n) = sup over v and over boundary vectors x,x' of one parity of <O>_x/<O>_x', O = |v><v| on the labels n chains away, everything beyond is the fixed point
    rng=np.random.default_rng(seed); N=3**c; pr=par(c); M,G,q=layer(model,c,theta)
    F=lambda X,K:np.tensordot(np.matmul(K.transpose(0,2,1),X).transpose(0,2,1),K,axes=([0,1],[0,1]))
    B=lambda X,K:np.tensordot(np.matmul(K,X),K,axes=([0,2],[0,2]))
    fix=np.eye(N)
    for _ in range(80): fix=B(B(fix,M),G); fix/=np.trace(fix)
    for n in range(1,nmax+1):
        best=0
        for p in (0,1):
            i=np.where(pr==p)[0]; w,U=np.linalg.eigh(fix[np.ix_(i,i)]); assert w[0]>0; Wn=U/np.sqrt(w)
            X=np.zeros((N,N)); X[np.ix_(i,i)]=np.eye(len(i))
            for _ in range(n): X=F(F(X,G),M); X/=np.trace(X)
            j=np.where(X.diagonal()>1e-12)[0]
            for t in range(6):
                v=np.zeros(N); v[j]=rng.normal(size=len(j)); old=0
                for it in range(200):
                    Y=np.outer(v,v)
                    for _ in range(n): Y=B(B(Y,M),G); Y/=np.trace(Y)
                    w,U=np.linalg.eigh(Wn.T@Y[np.ix_(i,i)]@Wn); r=w[-1]/w[0] if w[0]>1e-13*w[-1] else np.inf
                    if r==np.inf or r<old*(1+1e-9): old=max(old,r); break
                    old=r; x=np.zeros(N); y=np.zeros(N); x[i]=Wn@U[:,-1]; y[i]=Wn@U[:,0]; A1=np.outer(x,x); A2=np.outer(y,y)
                    for _ in range(n): A1=F(F(A1,G),M); A2=F(F(A2,G),M)
                    A1=A1[np.ix_(j,j)]; A2=A2[np.ix_(j,j)]; w,U=np.linalg.eigh(A2); W=U/np.sqrt(np.maximum(w,1e-13*w[-1])); w2,U2=np.linalg.eigh(W.T@A1@W); v=np.zeros(N); v[j]=W@U2[:,-1]; v/=np.linalg.norm(v)
                best=max(best,old)
        chk(); print(f"{model} c={c} theta={theta}: comparison constant C(n={n}) = {best:.6g}   log C = {np.log(best):.3e}",flush=True)
if __name__=='__main__':
    for model in ('kagome','star'):
        if 'spread' in sys.argv:
            for c in (2,3): twosided(model,c,6)
        if 'constant' not in sys.argv: continue
        for c in ((2,3,4) if model=='kagome' else (2,3)): [constant(model,c,6 if c<4 else 4,theta=th) for th in (0,1)]
    print("RESULT ltqo done; MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
