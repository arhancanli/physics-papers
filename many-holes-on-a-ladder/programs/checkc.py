"""PROGRAM C. One certificate checked in exact integer arithmetic, written from the statement in the paper (imports nothing of ours).
States are strings of site values 0 (empty), 1 (up), 2 (down), site 2*i+leg; |s> = c+ c+ ... |0> in the order of the sites. All numbers of g are
integers over D, or integers times sqrt(2) over D. Floating point only proposes a triangular matrix L; then M - L L^T is computed exactly
and its Frobenius norm is compared with a shift, in integers.   usage: checkc.py cert.npz [eps|kappa|ehat|X|Y]   (a word: control, must be refused)"""
import numpy as np, sys, itertools, resource, scipy.sparse as sp, scipy.sparse.linalg as sl
from fractions import Fraction as Fr
from math import isqrt
from flint import fmpz_mat
D=2**36*75; Q=88; S2=isqrt(2*4**Q)      # S2/2^Q <= sqrt(2) < (S2+1)/2^Q
def num(x):
    v=Fr(x)*D; assert v.denominator==1,x; return v.numerator
def psd(terms,den,B=None):
    """exact: M = (sum of mult*array + sqrt(2)*B)/den is positive? returns (answer, lowest eigenvalue in floating point)"""
    n=len(terms[0][1]); M=sum(float(m)*a.astype(float) for m,a in terms)/den
    if B is not None: M=M+B*(2**.5/den)
    assert all((a==a.T).all() for _,a in terms) and (B is None or (B==B.T).all())
    lam=np.linalg.eigvalsh(M)[0]
    if lam<=0: return False,lam
    L=np.tril(np.linalg.cholesky(M-lam/2*np.eye(n))); Li=np.rint(L*2.**(Q//2)).astype(np.int64); del L,M
    F=fmpz_mat(n,n,Li.ravel().tolist()); del Li; G=F*F.transpose(); del F
    sh=int(lam/2*2**Q)*den; f2=0; b2=0
    for i in range(n):
        row=[0]*n
        for m,a in terms: row=[r+(m<<Q)*v for r,v in zip(row,a[i].tolist())]
        if B is not None: bi=B[i].tolist(); row=[r+S2*v for r,v in zip(row,bi)]; b2+=sum(v*v for v in bi)
        row=[r-den*int(G[i,j]) for j,r in enumerate(row)]; row[i]-=sh; f2+=sum(r*r for r in row)
    rest=sh-isqrt(b2)-1; return rest>0 and rest*rest>=f2,lam
RUNG={0:[((0,0),1)],1:[((1,0),1),((0,1),1)],2:[((2,0),1),((0,2),1)],3:[((1,0),1),((0,1),-1)],4:[((2,0),1),((0,2),-1)],5:[((1,2),1),((2,1),-1)],6:[((1,1),1)],7:[((1,2),1),((2,1),1)],8:[((2,2),1)]}
def holes(s): return s.count(0)
def spin(s): return s.count(1)-s.count(2)
def tosites(states,index,B):
    """matrix B (multiples of 2^-30) between normalised rung states -> integers A1, B1 over D: A1 + sqrt(2) B1 between strings of sites"""
    Bi=np.rint(B*2.**30).astype(np.int64); assert (Bi*2.**-30==B).all(); S=np.zeros((len(index),len(states)),np.int64); p=np.zeros(len(states),int)
    for c,ds in enumerate(states):
        p[c]=sum(len(RUNG[x])==2 for x in ds)
        for ch in itertools.product(*[RUNG[x] for x in ds]): S[index[sum((c_[0] for c_ in ch),())],c]=np.prod([c_[1] for c_ in ch])
    m=p[:,None]+p[None,:]; f=D//2**30; assert f>>((m.max()+1)//2)<<((m.max()+1)//2)==f
    return S@np.where(m%2==0,Bi*(f>>(m//2)),0)@S.T, S@np.where(m%2==1,Bi*(f>>((m+1)//2)),0)@S.T
def exchange(s,i,j,c,col,index,A):
    """c (S.S' - nn'/4) on the sites i, j"""
    if s[i] and s[j] and s[i]!=s[j]: l=list(s);l[i],l[j]=l[j],l[i]; h=num(c/2); A[col,col]-=h; A[index[tuple(l)],col]+=h
def hopping(s,i,j,c,col,index,A):
    """-c (c+_i c_j + c+_j c_i), i < j: sign from the electrons between"""
    if (s[i]==0)!=(s[j]==0): l=list(s);l[i],l[j]=l[j],l[i]; A[index[tuple(l)],col]-=num(c)*(-1)**sum(x!=0 for x in s[i+1:j])
def sectors(m,vals):
    R={}
    for s in itertools.product(vals,repeat=2*m): R.setdefault((holes(s),spin(s)),[]).append(s)
    return R
def add(A,B,I,J,XA,XB,sg):
    A[np.ix_(I,I)]+=sg*XA[np.ix_(J,J)]; B[np.ix_(I,I)]+=sg*XB[np.ix_(J,J)]
def groups(pairs):
    R={}
    for i,(rest,j) in enumerate(pairs):
        if rest is not None: R.setdefault(rest,([],[])); R[rest][0].append(i); R[rest][1].append(j)
    return R.values()
mir=lambda s:sum((s[2*i:2*i+2] for i in range(len(s)//2-1,-1,-1)),())
def main(fn,dam=''):
    z=np.load(fn,allow_pickle=False); k,b=int(z['k']),int(z['b']); t,tr,Jl,Jr=[Fr(repr(float(v))) for v in z['par']]; d1,d3=Fr(repr(float(z['d1']))),Fr(repr(float(z['d3']))); d2,d4=[Fr(repr(float(z[v]))) if v in z.files else Fr(0) for v in ('d2','d4')]; eh,kap,eps=[Fr(float(z[n])) for n in ('ehat','kappa','eps')]; ok=True
    eps+=Fr(1,32) if dam=='eps' else 0; kap+=Fr(1,64) if dam=='kappa' else 0; eh-=Fr(1,1024) if dam=='ehat' else 0
    # X and Y between strings of sites
    X={}
    for (h,sz),st in sectors(k-1,(0,1,2)).items():
        if h==0: continue
        ix={s:i for i,s in enumerate(st)}; XA=np.zeros((len(st),)*2,np.int64); XB=XA.copy()
        for p in (0,1):
            nm='%d_%d_%d'%(h,sz,p)
            if 'X_'+nm in z.files and dam!='X': a,c=tosites([tuple(int(v) for v in np.unravel_index(q,(9,)*(k-1))) for q in z['key_'+nm]],ix,z['X_'+nm]); XA+=a; XB+=c
        X[h,sz]=(ix,XA,XB)
    yst=list(itertools.product((1,2),repeat=2*b)); yix={s:i for i,s in enumerate(yst)}; Y=z['Y'].copy()
    if dam=='Y': Y[1,1]+=.25
    YA,YB=tosites([tuple(5+v for v in q) for q in itertools.product(range(4),repeat=b)],yix,Y)
    turn=[yix[tuple(3-v for v in s)] for s in yst]; sg=np.array([(-1)**s.count(2) for s in yst]); inv=all((M==M.T).all() and (M[np.ix_(turn,turn)]*sg[:,None]*sg[None,:]==M).all() for M in (YA,YB)); print('Y symmetric, unchanged by the turn of all spins:',inv); ok&=inv
    def piece(N,src,szs,mu):
        """open undoped ladder of N rungs, minus Y and its mirror image at the ends, minus mu"""
        r=True; lo=9.
        for (h,sz),st in sectors(N,(1,2)).items():
            if sz not in szs: continue
            ix={s:i for i,s in enumerate(st)}; A=np.zeros((len(st),)*2,np.int64); B=np.zeros_like(A)
            for c,s in enumerate(st):
                for i in range(N): exchange(s,2*i,2*i+1,Jr,c,ix,A)
                for i in range(N-1): exchange(s,2*i,2*i+2,Jl,c,ix,A); exchange(s,2*i+1,2*i+3,Jl,c,ix,A)
            if src:
                for I,J in groups([(s[2*b:],yix[s[:2*b]]) for s in st]): add(A,B,I,J,YA,YB,-1)
                for I,J in groups([(s[:-2*b],yix[mir(s[-2*b:])]) for s in st]): add(A,B,I,J,YA,YB,-1)
            A[np.diag_indices(len(st))]-=num(mu); g,l=psd([(1,A)],D,B if src else None); r&=g; lo=min(lo,l)
        return r,lo
    # e <= (E_o(8) - E_o(6))/2 <= ehat; every spin multiplet has a state with S^z = 0
    st=sectors(8,(1,2))[0,0]; ix={s:i for i,s in enumerate(st)}; bd=[(2*i,2*i+1,Jr) for i in range(8)]+[(2*i+a,2*i+2+a,Jl) for i in range(7) for a in (0,1)]; ro=[];co=[];va=[]
    for c,s in enumerate(st):
        for i,j,J in bd:
            if s[i]!=s[j]: l=list(s);l[i],l[j]=l[j],l[i]; v=int(J*100); assert v==J*100; ro+=[c,ix[tuple(l)]];co+=[c,c];va+=[-v,v]
    H=sp.csr_matrix((np.array(va,np.int64),(ro,co)),shape=(len(st),)*2); v=np.rint(sl.eigsh(H.astype(float),1,which='SA',tol=1e-11)[1][:,0]*2**22).astype(np.int64); e8=Fr(int(v@(H@v)),200*int(v@v)); del H,ro,co,va,ix,st
    lo6=piece(6,False,(0,),Fr(-8))[1]-8; mu=Fr(int((lo6-1e-8)*2**32),2**32); g=piece(6,False,(0,),mu)[0] and (e8-mu)/2<=eh; print('e <= (E_o(8)-E_o(6))/2 <= %.9f <= ehat = %.9f: %s'%((e8-mu)/2,eh,g)); ok&=g
    for N in range(k-1,7): g,l=piece(N,True,range(-2*N,2*N+1),kap+N*eh); print('undoped piece of %d rungs: lowest eigenvalue minus (kappa + N ehat) about %.2e, proved >= 0: %s'%(N,l,g),flush=True); ok&=g
    # the windows, every number of holes, every S^z
    res={}; w1=Fr(1,k-1)
    for (n,sz),st in sorted(sectors(k,(0,1,2)).items()):
        if n==0: continue
        ix={s:i for i,s in enumerate(st)}; A=np.zeros((len(st),)*2,np.int64); B=np.zeros_like(A); fl=[];fr=[];xl=[];xr=[]
        for c,s in enumerate(st):
            P=[i for i in range(k) if 0 in s[2*i:2*i+2]]; dg=-eh*len(P)/k-eps*n/k; wl=[w1 if i in P or i+1 in P else Fr(0) for i in range(k-1)]; wr=[Fr(0)]*k
            for a,e in zip(P,P[1:]):
                N=e-a-1
                if N:
                    w=Fr(1,k-1-N); dg-=w*N*eh
                    for i in range(a+1,e): wr[i]=w
                    for i in range(a+1,e-1): wl[i]=w
            if P in ([0],[k-1]): dg+=kap/2
            if n==1: dg-=d1*Fr([k//2,(k-1)//2].count(P[0]),2)
            if n>=3: dg-=d3*n/k
            if n!=2 or P[-1]-P[0]>=2: dg-=(d2 if n!=2 else d4)*Fr(sum(holes(s[2*c_:2*c_+2]) for c_ in (k//2,(k-1)//2)),2)      # both are the same rung for odd k
            A[c,c]+=num(dg)
            for i in range(k-1):
                for a in (0,1): hopping(s,2*i+a,2*i+2+a,t*w1,c,ix,A); exchange(s,2*i+a,2*i+2+a,Jl*wl[i],c,ix,A)
            for i in range(k): hopping(s,2*i,2*i+1,tr/k,c,ix,A); exchange(s,2*i,2*i+1,Jr*wr[i],c,ix,A)
            fl.append(((s[:2],s[2*b+2:]),yix[s[2:2*b+2]]) if P==[0] else (None,0)); fr.append(((s[-2:],s[:-2*b-2]),yix[mir(s[-2*b-2:-2])]) if P==[k-1] else (None,0))
            for L,q,r in ((xl,s[:-2],s[-2:]),(xr,s[2:],s[:2])): L.append((r,X[holes(q),spin(q)][0][q]) if holes(q) else (None,0))
        for L in (fl,fr):
            for I,J in groups(L): add(A,B,I,J,YA,YB,1)
        for L,q in ((xl,1),(xr,-1)):
            gr={}
            for i,(r,j) in enumerate(L):
                if r is not None: gr.setdefault(r,([],[])); gr[r][0].append(i); gr[r][1].append(j)
            for r,(I,J) in gr.items(): _,XA,XB=X[n-holes(r),sz-spin(r)]; add(A,B,I,J,XA,XB,q)
        g,l=psd([(1,A)],D,B); o=res.get(n,(True,9.,0,0)); res[n]=(o[0] and g,min(o[1],l),max(o[2],len(st)),o[3]+1); ok&=g
    for n in sorted(res): print('windows with %d holes: %2d sectors, largest %3d, lowest eigenvalue about %.2e, all proved >= 0: %s'%(n,res[n][3],res[n][2],res[n][1],res[n][0]))
    print('k %d b %d t 1 t_r %s J_l %s J_r %s d1 %s d3 %s d2 %s d4 %s eps %.7f kappa %.7f damage: %s, peak %.0f MB'%(k,b,tr,Jl,Jr,d1,d3,d2,d4,eps,kap,dam or 'none',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1048576)); print('RESULT C','ALL PASSED' if ok else 'REFUSED')
if __name__=='__main__': main(*sys.argv[1:])
