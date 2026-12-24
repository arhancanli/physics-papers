# Exact diagonalisation of small chains (3 to 7 sites) with the impurity at the end, hopping 1, half filling. Floating point: an illustration.
# (a) local susceptibility at temperature zero against the length; for J < 0 the moment of the triplet instead (control);
# (b) moment of the doublet for an even number of sites; (c) the inequality of the lemma on the frozen impurity (all sectors, random weights),
#     and a control with a charge that is not increasing.
# usage: python3 -I small_chains.py
import itertools, resource, sys
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
NA=(3,5,7)
ok=True
def memory():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return m/1e6 if sys.platform=="darwin" else m/1e3
rng=np.random.default_rng(5)
def hop(n,t):
    h=np.zeros((n,n))
    for j in range(n-1): h[j,j+1]=h[j+1,j]=-(t if j==0 else 1.)
    return h
def confs(n,k): 
    c=[sum(1<<i for i in x) for x in itertools.combinations(range(n),k)];return c,{v:i for i,v in enumerate(c)}
def T1(n,k,h):
    c,ix=confs(n,k);R=[];C=[];V=[]
    for a,s in enumerate(c):
        for j in range(n-1):
            x=(s>>j)&1;y=(s>>(j+1))&1
            if x!=y: R.append(ix[s^(3<<j)]);C.append(a);V.append(h[j,j+1])   # neighbours: no sign
    return sp.csr_matrix((V,(R,C)),shape=(len(c),)*2),c,ix
def sector(n,J,t0,nu_tot,N,b=0.,diag=None):
    # nu_tot: S^z_tot+1/2 + ... : sectors: impurity up with (nu,nd), impurity down with (nu+1,nd-1)
    h=hop(n,t0);bl=[]
    nu,nd=nu_tot,N-nu_tot
    parts=[]
    for m,(a,b_) in((1,(nu,nd)),(-1,(nu+1,nd-1))):
        if 0<=a<=n and 0<=b_<=n: parts.append((m,a,b_))
    H=[[None]*len(parts) for _ in parts];Sz=[];info={}
    for i,(m,a,d) in enumerate(parts):
        A,ca,ia=T1(n,a,h);D,cd,idd=T1(n,d,h)
        K=sp.kron(A,sp.identity(len(cd)))+sp.kron(sp.identity(len(ca)),D)
        na=np.array([[c>>j&1 for j in range(n)] for c in ca],float).reshape(len(ca),n);ndn=np.array([[c>>j&1 for j in range(n)] for c in cd],float).reshape(len(cd),n)
        dz=J*m/2*.5*(np.repeat(na[:,0],len(cd))-np.tile(ndn[:,0],len(ca)))-b*m/2
        if diag is not None: dz-=diag(m,np.repeat(na,len(cd),0),np.tile(ndn,(len(ca),1)))
        H[i][i]=K+sp.diags(dz);Sz.append(np.full(len(ca)*len(cd),m/2));info[m]=(ca,ia,cd,idd,a,d)
    if len(parts)==2:
        # J/2 S^+ s^-_0 : down impurity (a+1,d-1) -> up (a,d): c+_{0d}c_{0u}; signs: site 0 first in each ordering, crossing N_up electrons
        ca,ia,cd,idd,a,d=info[1];ca2,ia2,cd2,idd2,a2,d2=info[-1];R=[];C=[]
        for x,s in enumerate(ca2):
            if s&1:
                for y,r in enumerate(cd2):
                    if not r&1: R.append(ia[s^1]*len(cd)+idd[r|1]);C.append(x*len(cd2)+y)
        sg=(-1)**(a2-1)
        F=sp.csr_matrix((np.full(len(R),J/2*sg),(R,C)),shape=(len(ca)*len(cd),len(ca2)*len(cd2)));H[0][1]=F;H[1][0]=F.T
    return sp.bmat(H,format='csr') if len(parts)>1 else H[0][0].tocsr(),np.concatenate(Sz)
def low(H):
    if H.shape[0]<900: w,v=np.linalg.eigh(H.toarray());return w[0],v[:,0]
    w,v=sl.eigsh(H,k=1,which='SA',tol=1e-11);return w[0],v[:,0]
print("(a) odd n, half filling, singlet: chi=2<S(H-E)^-1 S>; J<0: triplet moment <S^z> at S^z_tot=1")
for J in(2.,1.,.5,-1.):
    r=[]
    for n in NA:
        if J>0:
            H,S=sector(n,J,1.,(n-1)//2,n);e,v=low(H)          # impurity up: nu=(n-1)/2, nd=(n+1)/2 -> S^z_tot=0
            x,inf=sl.minres(H-e*sp.identity(H.shape[0]),S*v-v*(v@(S*v)),rtol=1e-9,maxiter=4000);x-=v*(v@x);r.append("n=%d: %.3f"%(n,2*(S*v)@x))
        else:
            H,S=sector(n,J,1.,(n+1)//2,n);e,v=low(H);H0,_=sector(n,J,1.,(n-1)//2,n);r.append("n=%d: %.4f (E1-E0 %.1e)"%(n,v@(S*v),e-low(H0)[0]))
    print("  J %5.2f"%J,r,flush=True)
print("(b) even n, half filling, doublet S^z_tot=1/2: <S^z> of the impurity")
for J in(4.,2.,1.,.5,-1.):
    r=[]
    for n in(2,4,6):
        H,S=sector(n,J,1.,n//2,n);e,v=low(H);r.append("n=%d: %.4f"%(n,v@(S*v)))
    print("  J %5.2f"%J,r,flush=True)
print("(c) order inequality: inf(H-mu Q)-inf(H) - [inf(H_+ -mu Q)-inf(H_+)] >= 0, all sectors")
def allmin(n,J,t0,mu,kap):
    f=lambda m,u,d:mu*(m/2+.5*((u-d)@kap));best=1e9
    for N in range(0,2*n+1):
        for nu in range(-1,n+1):
            if not any(0<=a<=n and 0<=N-a-0<=n for a in(nu,)) and not(0<=nu+1<=n and 0<=N-nu-1<=n): continue
            if not(0<=nu<=n and 0<=N-nu<=n) and not(0<=nu+1<=n and 0<=N-nu-1<=n): continue
            H,_=sector(n,J,t0,nu,N,diag=f);best=min(best,low(H)[0])
    return best
def frozen(n,J,t0,mu,kap):
    e=-mu/2
    for s in(1,-1):
        w=np.linalg.eigvalsh(hop(n,t0)+np.diag([s*J/4]+[0]*(n-1))-s*mu/2*np.diag(kap));e+=w[w<0].sum()
    return e
for J in(1.,3.,-1.,-3.):
    mn=1e9;viol=1e9
    for k in range(10):
        n=4;t0=[1.,2**.5][k%2];kap=np.sort(rng.random(n))[::-1];kap/=kap[0];mu=rng.choice([.1,.5,2.])
        z=np.zeros(n);d=(allmin(n,J,t0,mu,kap)-allmin(n,J,t0,0,z))-(frozen(n,J,t0,mu,kap)-frozen(n,J,t0,0,z));mn=min(mn,d)
        inc=kap[::-1].copy();inc[0]=0;d2=(allmin(n,J,t0,mu,-3*inc)-allmin(n,J,t0,0,z))-(frozen(n,J,t0,mu,-3*inc)-frozen(n,J,t0,0,z));viol=min(viol,d2)
    ok&=mn>-1e-9
    print("  J %5.2f smallest margin %.5f ; control with non-increasing Q %.5f"%(J,mn,viol),flush=True)
print("memory MB %.0f"%memory());print("RESULT","OK" if ok else "FAIL");sys.exit(0 if ok else 1)
