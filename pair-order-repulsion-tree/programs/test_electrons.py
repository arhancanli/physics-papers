"""NOT part of the proof.  The proofs use of a unit only: a kernel of even singlets, a gap g, contacts odd on both units.  The smallest unit with these properties is ONE site
with k = 1[n=1] (kernel |0>,|2>, g=1) and ordinary hopping as contact (norm 2).  There X=-1, v=1, a=0, nb=1/2.
Test A: exact electrons on trees of small grains against the second-order spin model.  Test B: the parity and spin gap on random weighted graphs.  Double precision."""
import itertools, numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import eigsh, LinearOperator
def spinless(n,N,t):
    b=[sum(1<<i for i in c) for c in itertools.combinations(range(n),N)]; ix={x:k for k,x in enumerate(b)}; r,c,v=[],[],[]
    for k,x in enumerate(b):
        for j in range(n):
            if x>>j&1:
                for i in range(n):
                    if t[i,j] and not x>>i&1:
                        lo,hi=min(i,j),max(i,j); s=bin((x>>(lo+1))&((1<<(hi-lo-1))-1)).count("1")
                        r.append(ix[(x^(1<<j))|(1<<i)]); c.append(k); v.append((-1)**s*t[i,j])
    return np.array(b),sp.csr_matrix((v,(r,c)),shape=(len(b),)*2)
def ground(n,Nu,Nd,t,k=1,vec=False):
    bu,Tu=spinless(n,Nu,t); bd,Td=spinless(n,Nd,t); occ=lambda b: ((b[:,None]>>np.arange(n))&1)
    ou,od=occ(bu),occ(bd); D=(ou.sum(1)[:,None]+od.sum(1)[None,:]-2*(ou@od.T)).astype(float); sh=D.shape; TdT=Td.T.tocsr()
    f=lambda x: (Tu@x.reshape(sh)+(TdT@x.reshape(sh).T).T+D*x.reshape(sh)).ravel()
    m=sh[0]*sh[1]
    if m<=2500:
        H=sp.kron(Tu,sp.identity(sh[1]))+sp.kron(sp.identity(sh[0]),Td)+sp.diags(D.ravel()); w,u=np.linalg.eigh(H.toarray())
    else: w,u=eigsh(LinearOperator((m,m),matvec=f,dtype=float),k=k,which='SA',ncv=80,maxiter=200000,tol=1e-13); o=np.argsort(w); w,u=w[o],u[:,o]
    return (w,u[:,0].reshape(sh),bu,bd) if vec else w
def paircorr(n,u,bu,bd):     # <b_x^* b_y>, b = pair creation or annihilation, x != y, and weight outside the kernel
    iu={x:k for k,x in enumerate(bu)}; idn={x:k for k,x in enumerate(bd)}; C=np.zeros((n,n))
    for x in range(n):
        for y in range(n):
            if x==y: continue
            f=lambda b,ix:[(k,ix[z^(1<<y)^(1<<x)]) for k,z in enumerate(b) if z>>y&1 and not z>>x&1]; A,B=f(bu,iu),f(bd,idn)
            C[x,y]=u[np.ix_([q for _,q in A],[q for _,q in B])].ravel()@u[np.ix_([q for q,_ in A],[q for q,_ in B])].ravel()   # both spins move alike: signs square to one
    return C
def spinmodel(n,N2,t):
    b=[s for s in range(1<<n) if bin(s).count("1")==N2]; ix={x:k for k,x in enumerate(b)}; H=np.zeros((len(b),)*2)
    for k,x in enumerate(b):
        for i in range(n):
            for j in range(i):
                if t[i,j] and (x>>i&1)!=(x>>j&1): H[k,k]-=t[i,j]**2; H[ix[x^(1<<i)^(1<<j)],k]-=t[i,j]**2
    w,u=np.linalg.eigh(H); v=u[:,0]; C=np.zeros((n,n))
    for x in range(n):
        for y in range(n):
            if x!=y: C[x,y]=sum(v[ix[z^(1<<x)^(1<<y)]]*v[k] for k,z in enumerate(b) if z>>y&1 and not z>>x&1)
    return w,C
def tree(sizes,lams,links):   # links (g,h,eps): one contact, all ends at different sites
    n=sum(sizes); o=np.cumsum([0]+sizes); t=np.zeros((n,n)); used=[0]*len(sizes)
    for g,p in enumerate(sizes): t[o[g]:o[g+1],o[g]:o[g+1]]=lams[g]*(1-np.eye(p))
    for g,h,e in links: i,j=o[g]+used[g],o[h]+used[h]; used[g]+=1; used[h]+=1; t[i,j]=t[j,i]=e
    return n,t,o
if __name__=="__main__":
    print("A. sizes, lam, A | E exact, E second order, rel. error | 4 bet^2, Re<a_G^* a_G'>/(4bet^2) exact, spin model | one-electron gap, bound 1-27/4 Theta")
    for lam in (.01,.02):
        for sizes,links in (([4,4],[(0,1)]),([4,3,3],[(0,1),(0,2)])):
            for A in (.25,4,16):
                l0=lam; l1=lam*.7; L=[l1]+[l0]*(len(sizes)-1); eps=l0*A**.5; n,t,o=tree(sizes,L,[(g,h,eps) for g,h in links])
                w,u,bu,bd=ground(n,n//2,n//2,t,vec=True); C=paircorr(n,u,bu,bd); ws,Cs=spinmodel(n,n//2,t)
                def rat(C):
                    m=lambda g,h: C[o[g]:o[g+1],o[h]:o[h+1]].sum(); r=[]
                    pr=[(0,1)]+([(1,2)] if len(sizes)==3 else [])
                    for g,h in pr: r.append(m(g,h)*4/sizes[g]/sizes[h]/ (((m(g,g)+sizes[g]/2)*4/sizes[g]**2*(m(h,h)+sizes[h]/2)*4/sizes[h]**2)**.5))
                    return np.round(r,4)
                odd=min(ground(n,n//2,n//2-1,t)[0],ground(n,n//2+1,n//2-0,t)[0]) if n<=8 else np.nan
                Th=2*abs(t).sum(1).max()
                print(sizes,lam,A,"| %.4e %.4e %.1e |"%(w[0],ws[0],abs(w[0]/ws[0]-1)),rat(C),rat(Cs),"| %.4f %.4f"%(odd-w[0],1-6.75*Th),flush=True)
    rng=np.random.default_rng(3); worst=9; n=5; cnt=0
    for trial in range(60):
        t=rng.random((n,n))*(rng.random((n,n))<rng.choice([.4,.7,1.])); t=np.triu(t,1); t=(t+t.T)*rng.choice([-1,1])
        if abs(t).sum()==0: continue
        Th=rng.uniform(.03,4/27); t*=Th/(2*abs(t).sum(1).max()); e={}
        for a in range(n+1):
            for b in range(a+1): e[a,b]=ground(n,a,b,t)[0]
        E=min(e.values()); od=min(v for k,v in e.items() if sum(k)%2)-E; sz=min(v for k,v in e.items() if k[0]!=k[1])-E
        worst=min(worst,od-(1-6.75*Th),sz-(1-6.75*Th)); cnt+=1
    print("B. random graphs, 5 units: %d cases, smallest (gap - bound) = %.4f"%(cnt,worst)); print("RESULT electrons", "ok" if worst>=0 else "VIOLATION")
