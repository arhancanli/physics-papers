"""PROGRAM TWO for the small windows (T_0, W_j, closing windows C_j): the whole cell as ONE matrix, no halves, no Lemma 1.
Own geometry (geo.py) and own tensors (loss1.py). For every sector of 2 S_z: A = form with w open, C = form with w cut; lo C.. : extreme eigenvalues of (C, A) give
   lo A <= C <= hi A, f = 1 - lo/hi (all outer states, both parities). Then PROOF of hi' A - C >= 0 and C - lo' A >= 0 by Cholesky with a shift that covers
   the rounding of the contraction (row sums of the contraction with absolute values) and of the factorisation (Rump 2006).
usage: direct.py PATCH:WINDOW ...   env R (weight of the cut), MB, NMAX, MARG (relative widening of the interval), T1 = one triangle's order seed"""
import os,sys,time; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); os.environ.setdefault('MB','290')
from loss1 import *
import scipy.linalg as sl, scipy.sparse.linalg as sp
u=2.**-53
# leg: (x,x') at the triangle -> label pair (y,y') in one of six codes 00, ss, 01, 02, 10, 20
CODE=-np.ones((3,3),int); CODE[0,0]=0; CODE[1,1]=CODE[2,2]=1; CODE[0,1]=2; CODE[0,2]=3; CODE[1,0]=4; CODE[2,0]=5
LEG=np.zeros((9,6)); pick=[(0,0),(1,1),(0,1),(0,2),(1,0),(2,0)]
full=np.einsum('sxy,suv->xuyv',g,g); assert np.allclose(full[:,:,1,1],full[:,:,2,2]) and np.allclose(full[:,:,1,2],0)
for c,(y,z) in enumerate(pick): LEG[:,c]=full[:,:,y,z].reshape(9)
SEL=np.zeros((6,9))
for y in range(3):
    for z in range(3):
        if CODE[y,z]>=0: SEL[CODE[y,z],3*y+z]=1.
assert np.allclose(LEG@SEL,B)                    # bond of rank 6
def form(N,cut,w,r,m,ab=False,rows=False):
    """all forms as arrays (6,)*n; rows=True: absolute values, columns summed: vector of row sums on 3^n labels"""
    T2_=np.abs(T2) if ab else T2; B_=np.abs(B) if ab else B; om=np.diag([1,r,r]).reshape(9); own={}
    for t in N.tri:
        for e in ordered(t): own.setdefault(e,[]).append(t)
    DT=np.float32 if os.environ.get('F32')=='1' else np.float64; cur=np.ones((),DT); ax=[]; peak=0
    if rows:                       # label y open (3), y' summed
        LR=np.zeros((9,3))
        for y in range(3):
            for z in range(3):
                if CODE[y,z]>=0: LR[:,y]+=np.abs(LEG[:,CODE[y,z]])
    for t in N.tri:
        A=T2_; a=[]; k=0
        for e in ordered(t):
            if e in N.cutset or (m and e==w): A=np.tensordot(A,om,axes=(k,0)); continue
            if e in N.legid: A=np.moveaxis(np.tensordot(A,LR if rows else LEG,axes=(k,0)),-1,k); a.append(('o',N.legid[e]))
            elif e in ax: A=np.moveaxis(np.tensordot(A,SEL,axes=(k,1)),-1,k); a.append(e)
            else: A=np.moveaxis(np.tensordot(A,LEG,axes=(k,0)),-1,k); a.append(e)
            k+=1
        con=[e for e in a if e in ax]; cur=np.tensordot(cur,A.astype(DT),axes=([ax.index(e) for e in con],[a.index(e) for e in con])); ax=[e for e in ax if e not in con]+[e for e in a if e not in con]; peak=max(peak,cur.nbytes)
        if os.environ.get('V'): print('   ',len(ax),cur.shape.count(6),'%.1f MB'%(cur.nbytes/1e6),flush=True)
    return np.transpose(cur,[ax.index(('o',i)) for i in range(N.nl)]).reshape(-1),peak
def order(N,cut,w):                # triangles in an order that keeps the open bonds few (greedy)
    inn={e for t in N.tri for e in ordered(t)}; cnt={}
    for t in N.tri:
        for e in ordered(t): cnt[e]=cnt.get(e,0)+1
    inner={e for e in cnt if cnt[e]==2 and e not in N.cutset}; rest=list(N.tri); fr=set(); out=[]
    import random
    rnd=random.Random(1); bestall=None
    for trial in range(400):
        rest=list(N.tri); fr=set(); out=[]; nl=0; pk=0
        while rest:
            cand=[t for t in rest if fr&set(ordered(t))] or ([rnd.choice(rest)] if not out else rest)
            def size(t): return len(fr^(set(ordered(t))&inner))+nl+sum(1 for e in ordered(t) if e in N.legid)
            lo=min(size(t) for t in cand); best=rnd.choice([t for t in cand if size(t)==lo]); rest.remove(best); out.append(best); new=(set(ordered(best))&inner)-fr; pk=max(pk,len(fr|new)+nl+sum(1 for e in ordered(best) if e in N.legid)); fr^=set(ordered(best))&inner; nl+=sum(1 for e in ordered(best) if e in N.legid); pk=max(pk,len(fr)+nl)
        if bestall is None or pk<bestall[0]: bestall=(pk,out)
    out=bestall[1]; print('   largest array of the contraction: 6^%d'%bestall[0],flush=True)
    return out
def run(spec):
    nm,win=spec.split(':'); r=float(os.environ.get('R','1.046875')); w=frozenset(((0,0),(1,0))); t0=time.time(); N=Net(SH[nm],window(win),w,r); T=TR(SH[nm]); own={}
    for t in T:
        for e in ordered(t): own[e]=own.get(e,0)+1
    N.cutset={e for e in window(win) if own.get(e)==2}; n=N.nl
    if n>int(os.environ.get('NMAX','8')): print(spec,'legs',n,'too many'); return
    N.tri=order(N,window(win),w); FA,p=form(N,None,w,r,0); FC,_=form(N,None,w,r,1); ra,_=form(N,None,w,r,0,True,True); rc,_=form(N,None,w,r,1,True,True); K=len(N.tri)*2000*(u if os.environ.get('F32')!='1' else 2.**-24)
    lab=np.array(np.unravel_index(np.arange(3**n),(3,)*n),dtype=np.int8).T; sz=(lab==1).sum(1).astype(int)-(lab==2).sum(1); lo,hi=9e9,-9e9; mn=9e9; dat=[]
    def block(F,s):
        L=lab[s]; C8=CODE.astype(np.int8); M=np.zeros((len(s),len(s)))
        for z0 in range(0,len(s),256):
            z1=min(z0+256,len(s)); ix=np.zeros((z1-z0,len(s)),np.int64); bad=np.zeros(ix.shape,bool)
            for q in range(n): c=C8[L[z0:z1,q][:,None],L[:,q][None,:]]; bad|=c<0; ix*=6; ix+=np.maximum(c,0)
            X=F[ix]; X[bad]=0; M[z0:z1]=X
        return M
    for m in range(0,n+1):
        s=np.nonzero(sz==m)[0]; A,C=block(FA,s),block(FC,s); A=(A+A.T)/2; C=(C+C.T)/2
        if len(s)<=1200: L=sl.cholesky(A,lower=True,overwrite_a=True); X=sl.solve_triangular(L,C,lower=True,overwrite_b=True); X=sl.solve_triangular(L,X.T,lower=True,overwrite_b=True); e=sl.eigvalsh((X+X.T)/2,overwrite_a=True); a,b=e[0],e[-1]; del L,X
        else:
            L=sl.cholesky(A,lower=True); op=sp.LinearOperator(A.shape,lambda x:sl.solve_triangular(L,C@sl.solve_triangular(L,x,lower=True,trans='T'),lower=True)); a=sp.eigsh(op,1,which='SA',tol=1e-7)[0][0]; b=sp.eigsh(op,1,which='LA',tol=1e-7)[0][0]
        lo=min(lo,a); hi=max(hi,b); dat.append((m,len(s),a,b)); A=C=None
    marg=float(os.environ.get('MARG','1e-4')); l2,h2=lo-marg*(hi-lo),hi+marg*(hi-lo); ok=True; sm=0.
    for m in range(0,n+1):
        s=np.nonzero(sz==m)[0]; A,C=block(FA,s),block(FC,s); A=(A+A.T)/2; C=(C+C.T)/2
        for Q,err in ((h2*A-C,1.01*K*(h2*ra[s].max()+rc[s].max())),(C-l2*A,1.01*K*(l2*ra[s].max()+rc[s].max()))):
            sh=err+4*(len(s)+3)*u*1.1*np.abs(np.diag(Q)).sum(); sm=max(sm,sh)
            try: sl.cholesky(Q-sh*np.eye(len(s)),lower=True,overwrite_a=True)
            except np.linalg.LinAlgError: ok=False
    print('RESULT direct %s legs %d triangles %d r %.6f: ratio in [%.6f, %.6f], f = %.5f | %s f <= %.5f (largest shift %.1e) | sector of the ends %s | %.0f s, %.0f MB'%(spec,n,len(N.tri),r,lo,hi,1-lo/hi,'PROVED (rounding bounds)' if ok else 'NOT PROVED',1-l2/h2,sm,[d[0] for d in dat if d[2]==lo or d[3]==hi],time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)),flush=True)
    if os.environ.get('CONTROL')=='1':   # a narrower interval must fail
        bad=False; l3,h3=lo+.01*(hi-lo),hi-.01*(hi-lo)
        for m in range(0,n+1):
            s=np.nonzero(sz==m)[0]; A,C=block(FA,s),block(FC,s)
            for Q in (h3*A-C,C-l3*A):
                try: sl.cholesky((Q+Q.T)/2,lower=True)
                except np.linalg.LinAlgError: bad=True
        print('   control (interval narrower by 1 per cent at both ends) fails:',bad,flush=True)
    # check of the forms against the product contraction of loss1.py
    rng=np.random.default_rng(5); ph=[v/np.linalg.norm(v) for v in rng.normal(size=(n,3))]; q=[np.array([v[y]*v[z] if c!=1 else v[1]**2+v[2]**2 for c,(y,z) in enumerate(pick)]) for v in ph]
    N0=Net(SH[nm],window(win),w,r); ids=[N.legid[e] for e in N0.legid]
    for mm,F in ((0,FA),(1,FC)):
        X=F.reshape((6,)*n)
        for v in q: X=np.tensordot(v,X,axes=(0,0))
        z=N0.val(mm,ph,False)[0]; assert abs(X/z-1)<1e-4,(X,z)
if __name__=='__main__':
    for a in sys.argv[1:]: run(a)
