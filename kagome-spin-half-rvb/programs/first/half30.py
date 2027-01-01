"""half30.py: conditions (2), (3) of two30.py for one half, with COUNTED rounding errors. Used by two30s.py for window S (10 legs of a half), where the general bounds of two30.half are as large as the smallest eigenvalue of (3).
Same Lemma, same tensors, same geometry, same words; different are only the order of the arithmetic and the bound for its errors. u = 2^-53, |X| = absolute values of the entries.
 (a) Contraction. An entry of a product of two arrays is a sum of terms; a term with an exact zero costs nothing. So the relative error (against the contraction of absolute values Ba) of an array grows by at most
     1 u for each term whose factor in the second (small, known) tensor is not zero: contract() counts them and returns the number kc: |B - fl B| <= kc u Ba. The entries of T2 are products of two rounded numbers +-1/sqrt 2 (6 u); LEG6, SEL6, r and its powers are exact.
 (b) Products of matrices of inner size n are summed in p pieces of inner size at most Q, each piece is computed into an array of its own and then added: every term goes through at most c = Q + p + 1 roundings, in whatever order the library works.
     y = B L has the error c u |B||L|, y y^T has the errors 2 c u + c u, relative to |B||L||L^T||B^T|.
 (c) L is the computed Cholesky factor of Z. |Z - L L^T| <= (rho + c) u |L||L^T| with rho measured: largest quotient |Z - fl(L L^T)| / (u |L||L^T|) over all entries.
 (d) R = S Z G + G Z S - sum over rows of B Z B^T / 2 is a sum of at most N arrays: N u for every term.
 Together: |R - fl R| <= u [ (4c + rho + 2 kc + N) sum_rows |B||L||L^T||B^T| / 2 + (2c + kS + kG + N) (|S||Z||G| + |G||Z||S|) ] entry by entry; the vector E contains the row sums of this bound, times 1.1 (second order, rounding of the bound itself).
     Then R - diag(E) > 0 is enough (two30.chol), and chol adds the error of the last factorisation.
Early stop: E is computed first. The positive part S Z G + G Z S comes first, every row only subtracts a positive matrix; so if R - diag(E) is not positive after some rows, it cannot be positive at the end.
env: Q (default 640), TESTS (number of tests on the way, default 8), STEP (seconds between two lines of progress, default 540)."""
import os,sys,time; import two30 as T; from two30 import *
FL=np.float64; U=2.**-53; Q=int(os.environ.get('Q','640')); BL={np.float64:(blas.dgemm,blas.dsyrk,blas.daxpy),np.float32:(blas.sgemm,blas.ssyrk,blas.saxpy)}; NEAR=1.1
def contract(hc,V,kV,r,ab=False):          # HalfCell.contract with the count of (a); V: bond tensor, kV: its own count
    f=np.abs if ab else (lambda x:x); om=np.diag([1,r,r]).reshape(9).astype(FL); cur=np.ones((),FL); ax=[]; kc=0; nz=lambda X,con:int(np.count_nonzero(X,axis=tuple(con)).max()) if con else 1; assert not any(hc.inn)
    for t in hc.order:
        if t is None: A=f(V).astype(FL); a=list(hc.bonds); ka=kV
        else:
            A=f(T2).astype(FL); a=[]; k=0; ka=6
            for e in ordered(t):
                if e in hc.cut: A=np.tensordot(A,om,axes=(k,0)); ka+=3; continue
                if e in hc.bonds: a.append(e); k+=1; continue
                M,x=(LEG6,0) if e in hc.legid else (SEL6,1) if e in ax else (f(LEG6),0); A=np.moveaxis(np.tensordot(A,M.astype(FL),axes=(k,x)),-1,k); ka+=nz(M,[x]); a.append(('o',hc.legid[e]) if e in hc.legid else e); k+=1
        con=[e for e in a if e in ax]; ib=[a.index(e) for e in con]; kc+=ka+nz(A,ib); cur=np.tensordot(cur,A,axes=([ax.index(e) for e in con],ib)); ax=[e for e in ax if e not in con]+[e for e in a if e not in con]
    return np.transpose(cur,[ax.index(('o',i)) for i in range(hc.n)]).reshape(-1),kc
class Blocks:                               # blocks of a form of 3^n x 3^n labels from its array of 6^n numbers; the legs in two groups, one table for each
    def __init__(s,n):
        s.n=n; s.lab=np.array(np.unravel_index(np.arange(3**n),(3,)*n),dtype=np.int8).T; z=(s.lab==1).sum(1).astype(int)-(s.lab==2).sum(1); s.sec={m:np.nonzero(z==m)[0] for m in range(-n,n+1)}; h=n//2; s.k=3**(n-h); s.tab=[]
        for w,a in ((h,6**(n-h)),(n-h,1)):
            l=s.lab[:3**w,n-w:]; ix=np.zeros((3**w,3**w),np.int64); bad=np.zeros(ix.shape,bool)
            for q in range(w): c=CODE[l[:,q][:,None],l[:,q][None,:]]; bad|=c<0; ix=ix*6+np.maximum(c,0)
            ix*=a; ix[bad]=-10**9; s.tab.append(ix.astype(np.int32))
        assert n<=11
    def get(s,F,m,mp,out=None):
        a,b=s.sec[m],s.sec[mp]; M=np.empty((len(a),len(b)),FL,order='F') if out is None else out; ah,al=a//s.k,a%s.k
        for z in range(0,len(b),256): c=b[z:z+256]; ix=s.tab[0][ah[:,None],(c//s.k)[None,:]]+s.tab[1][al[:,None],(c%s.k)[None,:]]; bad=ix<0; ix[bad]=0; X=F[ix]; X[bad]=0; M[:,z:z+256]=X
        return M
parts=lambda n:[(s,min(s+Q,n)) for s in range(0,n,Q)]; cost=lambda n:min(Q,n)+len(parts(n))+1
def add(Y,X):                               # Y += X (Fortran order, one rounding for every entry)
    y=Y.reshape(-1,order='F'); assert np.shares_memory(y,Y); z=BL[FL][2](X.reshape(-1,order='F'),y); assert z is y or np.shares_memory(z,y)
def mult(A,B,tri=False):                    # A B in pieces; tri: B lower triangular
    A,Y,X=np.asfortranarray(A),np.zeros((A.shape[0],B.shape[1]),FL,order='F'),np.zeros((A.shape[0],B.shape[1]),FL,order='F')
    for a,b in parts(B.shape[0]): e=b if tri else B.shape[1]; Z=BL[FL][0](1.,A[:,a:b],np.asfortranarray(B[a:b,:e]),beta=0.,c=X[:,:e],overwrite_c=1); assert np.shares_memory(Z,X); add(Y[:,:e],X[:,:e])
    return Y
def square(Y,s):                            # s Y Y^T in pieces, lower triangle, s a power of two
    P,X=np.zeros((len(Y),)*2,FL,order='F'),np.zeros((len(Y),)*2,FL,order='F')
    for a,b in parts(Y.shape[1]): Z=BL[FL][1](s,Y[:,a:b],beta=0.,c=X,lower=1,overwrite_c=1); assert np.shares_memory(Z,X); add(P,X)
    return P
def factor(z):                              # L and rho + c of (c)
    n=len(z); L=np.tril(sl.cholesky(z,lower=True)).astype(FL); La=np.abs(L); rho=0.
    for s in range(0,n,512):
        P=np.zeros((min(512,n-s),n),FL); A=P.copy()
        for a,b in parts(n): P+=L[s:s+512,a:b]@L[:,a:b].T; A+=La[s:s+512,a:b]@La[:,a:b].T
        d=np.abs(z[s:s+512]-P); zero=A==0; assert not d[zero].any(); A[zero]=1; rho=max(rho,float((d/A).max()))
    return np.asfortranarray(L),1.01*rho/U+cost(n)
def bond(vec,words,r,side):                 # bond tensor, the one of absolute values, count: at most 2^g words (N or Z on every step) meet in one entry
    X=bondtensor(vec,words,r,side).astype(FL); Xa=np.zeros(X.shape)
    for v,w in zip(vec,words):
        if v!=0: Xa+=np.abs(bondtensor([abs(v)],[w],r,side))
    return X,Xa.astype(FL),2**len(words[0])+1
def matrices(D,side,name,r,g,words,hc,want,tests=8,test=None):
    """{m: (R_m, lower triangle, E_m)} for the sectors m in want; test(m,R,E,i) after some rows: False = stop"""
    B=Blocks(hc.n); sec=B.sec; V=D['V'+side+name]; l=D['l'+side+name]; ch=[T.chargeof(v,words,side) for v in V]; near=sorted({m+s*q for m in want for q in ch for s in (1,-1) if m+s*q in sec}); N=2*len(V)+4; L={}; kL={}; T1=time.time(); last=[T1]
    def tell(what,i):
        if time.time()-last[0]>float(os.environ.get('STEP','540')): last[0]=time.time(); say('  progress:',what,'row',i,'of',len(V),'%.0f s for this pass'%(time.time()-T1))
    for m in near: L[m],kL[m]=factor(D['Z%s%s_%d'%(side,name,m)].astype(FL))
    La={m:np.abs(x) for m,x in L.items()}; E={m:np.zeros(len(sec[m])) for m in want}; ks=[]; one=lambda n:np.ones(n,FL)
    say('  factors of Z: sectors %d..%d, largest rho + c %.0f, Q %d, largest c %d'%(near[0],near[-1],max(kL.values()),Q,max(cost(len(sec[m])) for m in near)))
    for i,v in enumerate(V):                # first pass: bounds
        X,Xa,kV=bond(v,words,r,side); kc=contract(hc,X,kV,r)[1] if i<0 else None; Fa,ka=contract(hc,Xa,kV,r,True); ks.append(ka); q=ch[i]
        for m in sec:
            if m-q not in sec or not (m in want or m-q in want): continue
            b=B.get(Fa,m,m-q)
            for (mm,mo,Y) in ((m,m-q,b),(m-q,m,b.T)):
                if mm in want: k=(3*cost(len(sec[mo]))+kL[mo]+2*ka+N)*U*NEAR; E[mm]+=.5*k*(Y@(La[mo]@(La[mo].T@(Y.T@one(len(sec[mm]))))))
        tell('bounds,',i+1)
    del La; R={}; wN=[float(w=='N'*g) for w in words]; (FS,kS),(FG,kG)=[contract(hc,(b:=bond(x,words,r,side))[0],b[2],r) for x in (l,wN)]; (FSa,kSa),(FGa,kGa)=[contract(hc,(b:=bond(x,words,r,side))[1],b[2],r,True) for x in (l,wN)]
    assert all(T.chargeof([1.],[w],side)==0 for v,w in zip(l,words) if v!=0); info=dict(contraction=max(ks),S=kSa,G=kGa)
    for m in want:
        Z=D['Z%s%s_%d'%(side,name,m)].astype(FL); S=B.get(FS,m,m); G=B.get(FG,m,m); x=mult(mult((S+S.T)/2,Z),G); R[m]=np.zeros(x.shape,FL,order='F'); add(R[m],np.asfortranarray(x+x.T)); del x,S,G; Sa=B.get(FSa,m,m); Sa=(Sa+Sa.T)/2; Ga=B.get(FGa,m,m); Z=np.abs(Z); w=one(len(Z)); k=(2*cost(len(Z))+max(kS,kSa)+max(kG,kGa)+N)*U*NEAR
        e=k*(Sa@(Z@(Ga@w))+Ga.T@(Z@(Sa@w))); E[m]+=e; say('  sector',m,'dim',len(Z),'bound for the rounding errors: largest %.3g median %.3g, of it S Z G %.2g'%(E[m].max(),np.median(E[m]),e.max()),'counts',info); del Sa,Ga,Z
    del FS,FG,FSa,FGa; T1=time.time(); at={len(V)*j//tests for j in range(1,tests)}
    for i,v in enumerate(V):                # second pass: R
        X,Xa,kV=bond(v,words,r,side); F,kc=contract(hc,X,kV,r); assert kc<=ks[i]; q=ch[i]
        for m in sec:
            if m-q not in sec or not (m in want or m-q in want): continue
            b=B.get(F,m,m-q)
            if m in want: add(R[m],square(mult(b,L[m-q],True),-.5))
            if m-q in want: add(R[m-q],square(mult(b.T,L[m],True),-.5))
        tell('products,',i+1)
        if test and i+1 in at:
            for m in want:
                if not test(m,R[m],E[m],i+1): return None
    return {m:(R[m],E[m]) for m in want}
def positive(R,e):                          # R (lower triangle) - diag(e) > 0 ?
    A=np.asfortranarray(np.tril(R)); A+=np.tril(A,-1).T; return chol(A,e)
def judge(m,R,E):                           # floating point, for the log only: smallest eigenvalue, and which of the two failed
    A=np.tril(R); A+=np.tril(A,-1).T; n=len(A)
    if n<=1500: w=sl.eigvalsh(A)[0]
    else:
        try: c=sl.cho_factor(A,lower=True)
        except np.linalg.LinAlgError: return float('nan'),0.
        x=np.random.default_rng(1).normal(size=n)
        for _ in range(60): x/=np.linalg.norm(x); x=sl.cho_solve(c,x)
        x/=np.linalg.norm(x); w=float(x@(A@x)); del c
    s=0.
    for f in (1.,1.5,2.,3.,5.,8.,12.,20.,50.,100.,1e3,1e4):
        if not positive(R,f*E)[0]: break
        s=f
    return float(w),s
def half(D,side,name,r,g,words,hc):
    sec=Blocks(hc.n).sec; want=sorted(sec) if T.SECT is None else sorted(T.SECT); ok=True; worst=9e99; sh=0.
    for m in want:
        z=D['Z%s%s_%d'%(side,name,m)]; assert np.array_equal(z,z.T); a,_=chol(np.array(z,order='F'),0.); say('  (2) sector',m,a); ok&=a
        if not a: return False,float('nan'),0.
    def test(m,R,E,i):
        a,_=positive(R,E); say('  (3) sector',m,'after',i,'rows:','still positive' if a else 'NOT positive: STOP, (3) cannot hold with these bounds')
        if not a: w,room=judge(m,R,E); say('  (3) sector',m,'after',i,'rows, floating point: smallest eigenvalue %.4g, largest bound %.3g, room %g'%(w,E.max(),room),'(the matrix itself is positive so far: the bound is too large)' if w>0 else '(the matrix itself has a negative direction)')
        return a
    M=matrices(D,side,name,r,g,words,hc,want,int(os.environ.get('TESTS','8')),test)
    if M is None: return False,float('nan'),0.
    for m,(R,E) in M.items():
        a,s=positive(R,E); w,room=judge(m,R,E); say('  (3) sector',m,'PROVED' if a else 'NOT proved','| floating point: smallest eigenvalue of (3) %.4g, largest bound %.3g, room %g'%(w,E.max(),room),'' if a else '(the matrix itself is positive: only the bound is too large)' if w>0 else '(the matrix itself has a negative direction)'); ok&=a; worst=min(worst,w); sh=max(sh,s)
    return ok,worst,sh
