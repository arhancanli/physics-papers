"""Floating-point test (not part of the proof) of the quoted Theorem 4.2 in discrete time, for blocks like those of the paper: one or two contact
modes and a two-level system in the place of the localised electron (the particle-hole map acts on it as tau -> -tau, tau_x -> tau_x).
Full traces over the Fock space of small tori; the largest ratio (left side)/(right side) over all bond functions h, by an eigenvalue, and over w,
by alternating maximisation, must be at most 1.  Controls with a wrong sign must show violations.
"""
import numpy as np, sys, time, resource
GS=.8; KS=.35
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1)
sx=np.array([[0,1.],[1,0]]); sz=np.diag([1.,-1.]); ann=np.array([[0,1.],[0,0]])
def kr(*x):
    r=np.eye(1)
    for y in x: r=np.kron(r,y)
    return r
def setup(Ls,m,glue):
    d=len(Ls); Bs=[tuple(b) for b in np.ndindex(*Ls)]; nb=len(Bs); gd=2 if glue else 1; loc=2**m*gd
    # local block: modes first then glue; global = product of blocks, JW over blocks with local parity
    la=[kr(*([sz]*a+[ann]+[np.eye(2)]*(m-a-1)+[np.eye(gd)])) for a in range(m)]; lP=kr(*([sz]*m+[np.eye(gd)]))
    emb=lambda X,i,odd: kr(*([lP if odd else np.eye(loc)]*i+[X]+[np.eye(loc)]*(nb-i-1)))
    bonds=[]
    for i,B in enumerate(Bs):
        for mu in range(d):
            s=(-1)**sum(B[:mu])*((-1)**(Ls[mu]//2-1) if B[mu]==Ls[mu]-1 else 1); B2=list(B); B2[mu]=(B[mu]+1)%Ls[mu]; bonds.append((i,Bs.index(tuple(B2)),s))
    return Bs,la,lP,emb,bonds,loc,gd
def evenrand(m,gd,scale,sym):
    # random even real operator = polynomial of the block, returned together with its beta image; words in letters, glue factor
    K=[];
    for _ in range(14):
        r=rng.integers(0,3) if m>1 else rng.integers(0,2); w=[(int(rng.integers(m)),int(rng.integers(2))) for _ in range(2*r)]; g=int(rng.integers(4)) if gd==2 else 0
        K.append((scale*rng.normal(),w,g))
    return K
def build(K,la,lP,m,gd,beta,sym,glueconj=True):
    gl=[np.eye(2),sz,sx,sz@sx] if gd==2 else [np.eye(1)]
    n=len(lP); M=np.zeros((n,n))
    for (x,w,g) in K:
        X=np.eye(n)
        for (a,t) in w:
            l=la[a].T if t else la[a]
            if beta: l=(lP@la[a]) if t else (la[a].T@lP)      # beta(c*)=Pi c, beta(c)=c* Pi
            X=X@l
        gg=gl[g]
        if beta and gd==2 and glueconj: gg=sx@gg@sx          # tau->-tau, tau_x->tau_x
        X=X@np.kron(np.eye(2**m),gg)
        M+=x*(X+X.T if sym else X)
    w_,v_=(None,None)
    # exponential by scaling
    Y=M/2**8; Z=np.eye(n)+Y+Y@Y/2+Y@Y@Y/6+Y@Y@Y@Y/24
    for _ in range(8): Z=Z@Z
    return Z
def run(Ls,m,glue,n,flux=True,sgnmode=None,mirror=True,sym=False,w=None):
    Bs,la,lP,emb,bonds,loc,gd=setup(Ls,m,glue); nb=len(Bs); eps=[(-1)**sum(B) for B in Bs]; dim=loc**nb
    steps=[(int(rng.integers(m)),int(rng.integers(2)),abs(rng.normal())*GS+.1) for _ in range(n)]
    c=[[emb(la[a],i,True) for a in range(m)] for i in range(nb)]
    def psi(i,k):
        a,t,g=steps[k]; x=c[i][a]
        if eps[i]==1: return x.T if t==0 else x
        return x if t==0 else -x.T
    S=[]
    for k in range(n):
        K=evenrand(m,gd,KS,sym); G=np.eye(1)
        Ge=build(K,la,lP,m,gd,False,sym); Go=build(K,la,lP,m,gd,mirror,sym)
        for i in range(nb): G=np.kron(G,Ge if eps[i]==1 else Go)
        Vk=np.eye(dim); a,t,g=steps[k]
        for (i,j,s) in bonds:
            if not flux: s=1
            if sgnmode is not None and a in sgnmode: s=-s*1.0 if sgnmode[a]=='-' else s
            e,o=(i,j) if eps[i]==1 else (j,i); Vk=Vk+g*s*(psi(e,k)@(psi(o,k)@Vk))
        S.append(Vk@G)
    L=[[psi(i,k) for i in range(nb)] for k in range(n)]
    # prefix products: suffix[k]=S_{k-1}..S_0 , prefix[k]=S_{n-1}..S_k
    right=[np.eye(dim)]
    for k in range(n): right.append(S[k]@right[-1])
    Z=np.trace(right[n]); g=[s[2] for s in steps]
    if w is None: w=rng.normal(size=(n,n)); w=w-w.T
    # time ordered <X_B X_B'>: dynamic programme over subsets of the four letters: exterior-algebra trick with 2 commuting words is replaced by direct enumeration of pairs
    # A[B][k>l] ; use operators: state = partial product with letters 'opened'; do it by transfer: P0, P1[B,l], P2[B] (word closed), P11[(B,l),(B',l')], P3[(B),(B',l')], P4[B,B']
    pi={}; Q=None
    pairs=[(k,l) for k in range(n) for l in range(k)]; Q=np.zeros((len(pairs),len(pairs),nb,nb)); ix={p:q for q,p in enumerate(pairs)}
    mid={}
    def between(p,q):  # product S_{q-1}...S_{p}  (steps p..q-1)
        if (p,q) not in mid:
            X=np.eye(dim)
            for k in range(p,q): X=S[k]@X
            mid[p,q]=X
        return mid[p,q]
    for (k,l) in pairs:
        for (k2,l2) in pairs:
            coef=(g[k]*g[l]*g[k2]*g[l2])**.5
            for i in range(nb):
                for j in range(i,nb):
                    lst=[(k,i,0),(l,i,1),(k2,j,2),(l2,j,3)]; o=sorted(range(4),key=lambda x:-lst[x][0]); sg=1
                    for x in range(4):
                        for y in range(x): sg*=-1 if o[y]>o[x] else 1
                    seq=[lst[x] for x in o]
                    X=None; last=0
                    for (kk,b,_) in reversed(seq):     # earliest first; letter of step kk stands left of S_kk
                        B_=between(last,kk+1) if kk+1>last else None
                        if B_ is not None: X=B_ if X is None else B_@X
                        last=max(last,kk+1); X=L[kk][b]@X
                    X=between(last,n)@X if last<n else X
                    t=sg*eps[i]*eps[j]*coef*np.trace(X); Q[ix[k,l],ix[k2,l2],i,j]=t; Q[ix[k2,l2],ix[k,l],j,i]=t
    D=np.zeros((len(bonds),nb))
    for b,(i,j,s) in enumerate(bonds): D[b,i]+=1; D[b,j]-=1
    best=-9
    for _ in range(4):
        u=rng.normal(size=len(pairs)); u/=np.linalg.norm(u)
        for _ in range(12):
            M=np.einsum('a,abij,b->ij',u,Q,u); e,h=np.linalg.eigh(D@((M+M.T)/2)@D.T); phi=D.T@h[:,-1]
            q=np.einsum('abij,i,j->ab',Q,phi,phi); e2,uu=np.linalg.eigh((q+q.T)/2); u=uu[:,-1]
        best=max(best,e2[-1]/Z)
    return Z,best      # sum_{k>l} g g w^2 = |w|^2/2 is normalised to 1
if __name__=='__main__':
    t=time.time(); worst=0.; viol=0
    for GS,KS in ((.8,.35),(.2,.1),(2.,.35)):
        for (Ls,m,glue,n,R) in (((2,),2,True,5,25),((2,2),1,True,4,4),((2,2),2,False,4,6),((4,),2,False,4,4)):
            r=[run(Ls,m,glue,n) for _ in range(R)]; print('g',GS,'k',KS,Ls,'orbitals',m,'glue',glue,'steps',n,'samples',R,'min Z %.3g'%min(x[0] for x in r),'max ratio %.4f'%max(x[1] for x in r),flush=True); worst=max([worst]+[x[1] for x in r]); assert min(x[0] for x in r)>0
        for nm,kw in (('odd blocks not mirrored',dict(mirror=False)),('flux 0',dict(flux=False)),('orbital 1 with sign -',dict(sgnmode={1:'-'}))):
            for (Ls,m,glue,n,R) in (((2,),2,True,5,25),((2,2),2,False,4,5)):
                r=[run(Ls,m,glue,n,**kw) for _ in range(R)]; bad=sum(1 for x in r if x[0]<0 or x[1]>1+1e-9); print('  control',nm,Ls,'violations',bad,'of',R,'max ratio %.3f'%max(x[1] for x in r),flush=True); viol+=bad
    print('time %.0f s, memory %.0f MB'%(time.time()-t,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
    good=worst<1 and viol>0; print(('RESULT Gaussian domination: largest ratio %.3f, violations in the controls %d'%(worst,viol)) if good else 'FAILED'); sys.exit(0 if good else 1)
