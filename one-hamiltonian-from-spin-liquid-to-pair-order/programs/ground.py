# own program: ground states of H_star = sum over hexagons (1 - Pi_star), 12-site blocks, on small kagome tori; order; controls
# usage: ground.py Lx Ly flux|uniform N r sweeps
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lat import *; import itertools,time; import scipy.sparse as sp
Lx,Ly=int(sys.argv[1]),int(sys.argv[2]); L=small(Lx,Ly); n=L.n; low=(1<<n)-1
def masks(sites,k): return np.array([sum(1<<x for x in c) for c in itertools.combinations(sites,k)],dtype=np.int64)
def states(sites,nu,nd):
    out=[]
    for u in itertools.combinations(sites,nu):
        rest=[x for x in sites if x not in u]; um=sum(1<<x for x in u); m=masks(rest,nd); out.append(m<<n|um)
    return np.sort(np.concatenate(out)) if out else np.zeros(0,np.int64)
def bl(ts,g): return [(L.bonds[3*t+i][2],L.bonds[3*t+i][3],g[3*t+i]) for t in ts for i in range(3)]
def starbasis(q,g,cache={}):
    T=L.star(q); cnt={}
    for t in T:
        for x in L.tri[t]: cnt[x]=cnt.get(x,0)+1
    sites=sorted(cnt); legs=[x for x in sites if cnt[x]==1]; assert len(sites)==12 and len(legs)==6
    b=bl(T,g); pw=[(np.zeros(1,np.int64),np.ones(1))]
    for j in range(1,7):
        pw.append(addpairs(*pw[-1],b,n) if len(pw[-1][0]) else pw[-1])
    def sector(nu,nd):
        st=states(sites,nu,nd); I=[];J=[];X=[];m=0
        for j in range(0,min(nu,nd)+1):
            a,bb=nu-j,nd-j
            if a+bb>6 or len(pw[j][0])==0: continue
            for A in itertools.combinations(legs,a):
                for B in itertools.combinations([x for x in legs if x not in A],bb):
                    c,v=pw[j]
                    for x in A: c,v=addone(c,v,x,0,n)
                    for x in B: c,v=addone(c,v,x,1,n)
                    if len(c)==0: continue
                    I.append(np.searchsorted(st,c).astype(np.int32)); J.append(np.full(len(c),m,np.int32)); X.append(v/np.linalg.norm(v)); m+=1
        if m==0: return st,(sp.csr_matrix((len(st),1)),np.zeros((1,0)))
        M=sp.csr_matrix((np.concatenate(X),(np.concatenate(I),np.concatenate(J))),shape=(len(st),m)); e,V=np.linalg.eigh((M.T@M).toarray()); k=e>1e-9
        return st,(M,V[:,k]/np.sqrt(e[k]))
    return sites,sector
def prep(g,NU,ND,codes):
    R=[]
    for q in range(len(L.pts)):
        sites,sector=starbasis(q,g); rest=[x for x in range(n) if x not in sites]
        gt=np.array([[1 if t>r else 0 for r in rest] for t in sites],dtype=np.int64).reshape(12,len(rest))
        for nu in range(NU+1):
            for nd in range(ND+1):
                a,b=NU-nu,ND-nd
                if nu+nd>12 or a+b>len(rest): continue
                sR=states(rest,a,b); st,Q=sector(nu,nd)
                if len(st)==0 or len(sR)==0: continue
                oS=(st&low)|(st>>n); oR=(sR&low)|(sR>>n)
                bS=((oS[:,None]>>np.array(sites))&1)@gt; bR=((oR[:,None]>>np.array(rest,dtype=np.int64))&1).reshape(len(sR),len(rest))
                sg=(1-2*((bS@bR.T)&1)).astype(np.int8)
                idx=np.searchsorted(codes,st[:,None]+sR[None,:]).astype(np.int32)
                R.append((q,idx,sg,Q))
        peak()
    return R
def sweep(R,V):
    for q,idx,sg,Q in R:
        for j in range(V.shape[1]):
            X=V[idx,j]*sg; M,Z=Q; V[idx,j]=(M@(Z@(Z.T@(M.T@X))))*sg
def energy(R,V):
    r=V.shape[1]; G=np.zeros((r,r))
    for q,idx,sg,Q in R:
        Y=[]; 
        M,Z=Q; C=[Z.T@(M.T@(V[idx,j]*sg)) for j in range(r)]; X=[V[idx,j] for j in range(r)]
        for i in range(r):
            for j in range(r): G[i,j]+=np.vdot(X[i],X[j])-np.vdot(C[i],C[j])
    return G
def mul(V,Z):
    for a in range(0,len(V),20000): V[a:a+20000]=V[a:a+20000]@Z
def orth(V):
    if len(V)<200000: V[:]=np.linalg.qr(V)[0]; return      # also if a sweep has made the block rank deficient
    for _ in range(2): mul(V,np.linalg.inv(np.linalg.cholesky(V.T@V)).T)
def kernel(g,NU,ND,r,sw):
    codes=states(range(n),NU,ND); R=prep(g,NU,ND,codes); rng=np.random.default_rng(3)
    V=rng.normal(size=(len(codes),r)); orth(V)
    for it in range(sw):
        sweep(R,V); orth(V)
        if it%5==4 or it==sw-1:
            w,Z=np.linalg.eigh(energy(R,V)); mul(V,Z)
            if w[0]>1e-9 and it>10 and abs(w[0]-old)<1e-6*w[0]: break
            old=w[0]
        peak()
    return codes,R,V,w
def classes():
    # coverings by arrows; singlets s_i->s_{i+1}; class by reversal of hexagons
    own=[[] for _ in range(n)]
    for t,T in enumerate(L.tri):
        for x in T: own[x].append(t)
    cov=[]
    for m in range(1<<n):
        use=[own[x][m>>x&1] for x in range(n)]; c=[0]*len(L.tri)
        for t in use: c[t]+=1
        if all(k%2==0 for k in c): cov.append(m)
    S=set(cov); hexs=[]
    for q in range(len(L.pts)):
        cnt={}
        for t in L.star(q):
            for x in L.tri[t]: cnt[x]=cnt.get(x,0)+1
        hexs.append(sum(1<<x for x in cnt if cnt[x]==2))
    cl={}; k=0
    for m in cov:
        if m in cl: continue
        st=[m]; cl[m]=k
        while st:
            a=st.pop()
            for h in hexs:
                if a^h not in cl: cl[a^h]=k; st.append(a^h)
        k+=1
    out=[]
    for m in cov:
        D=[]
        for t,T in enumerate(L.tri):
            i=[a for a in range(3) if own[T[a]][m>>T[a]&1]==t]
            if len(i)==2: D.append((T[i[0]],T[i[1]],t,i[0]) if i[1]-i[0]==1 else (T[i[1]],T[i[0]],t,i[1]))
        out.append((cl[m],D))
    return k,out
def psi(g,k):
    c,v=np.zeros(1,np.int64),np.ones(1); b=bl(range(len(L.tri)),g); W=[1.0]
    for j in range(1,k+1):
        c,v=addpairs(c,v,b,n); v=v/j; W.append(float(v@v)) if len(v) else W.append(0.0)
        peak()
    return c,v,W
if __name__=='__main__':
    good=True; t0=time.time(); g=L.flux() if sys.argv[3]=='flux' else np.ones(len(L.bonds),int)
    for a in sys.argv[4].split(','):
        N=int(a); r=int(sys.argv[5]); NU,ND=(N+1)//2,N//2
        codes,R,V,w=kernel(g,NU,ND,min(r,1 if N==0 else 10**9),int(sys.argv[6]))
        msg=f'{Lx}x{Ly} {sys.argv[3]} N={N} dim {len(codes)} lowest energies in the block {np.array2string(w,precision=7,suppress_small=True)} zero: {(w<1e-7).sum()}'
        if N==n:
            k,cov=classes(); K=np.zeros((len(codes),k)); sgn=[set() for _ in range(k)]; singles=np.zeros((len(codes),len(cov))) if n<=18 else None
            base={}
            for j,(c,D) in enumerate(cov):
                cc,v=np.zeros(1,np.int64),np.ones(1)
                for x,y,t,i in D: cc=np.concatenate([cc|1<<x|1<<(y+n),cc|1<<y|1<<(x+n)]); v=np.concatenate([v,-v])/np.sqrt(2)
                ii=np.searchsorted(codes,cc); K[ii,c]+=v; singles[ii,j]=v
                c2,v2=np.zeros(1,np.int64),np.ones(1)
                for x,y,t,i in D: c2,v2=addpairs(c2,v2,[(x,y,g[3*t+i])],n)
                sgn[c].add(int(np.sign(v2[0]*v[np.nonzero(cc==c2[0])[0][0]])))
            q,_=np.linalg.qr(K); eK=np.trace(energy(R,q))
            c,v,W=psi(g,n//2) if n==12 else (None,None,None)
            P=np.zeros(len(codes))
            for j,(cl,D) in enumerate(cov):
                c2,v2=np.zeros(1,np.int64),np.ones(1)
                for x,y,t,i in D: c2,v2=addpairs(c2,v2,[(x,y,g[3*t+i])],n)
                P[np.searchsorted(codes,c2)]+=v2
            nP=np.linalg.norm(P); res=np.linalg.norm(P-q@(q.T@P))/nP if nP>1e-9 else float('nan')
            msg+=f'\n   coverings {len(cov)} rank of single coverings {np.linalg.matrix_rank(singles)} classes {k}; signs in each class {[sorted(s) for s in sgn]}; energy of the four published sums {eK:.2e}; part of Psi_(V/2) outside their span {res:.2e}, norm^2 {nP**2:.4f}'
        z=int((w<1e-7).sum())
        if sys.argv[3]=='flux': good&=(z==(0 if N%2 else (1 if N<n else min(r,5) if n==12 else 4)))
        if N==n and n==18: good&=(res<1e-9 and eK<1e-9) if sys.argv[3]=='flux' else (res>.99 and eK>1)
        print(msg,f' [{time.time()-t0:.0f}s, {peak():.0f} MB]',flush=True)
    print('ground.py','passed' if good else 'FAILED'); sys.exit(0 if good else 1)
