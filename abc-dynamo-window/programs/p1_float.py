"""Program 1: floating point with a-priori rounding bounds.  The mathematical parts share no code with program 2; the function main()
(reads the list, writes the log) is the same text in both.

Proves the statements of a list (kinds cover, rectc, nonreal; see p2_interval.py and README.md).
What is trusted: numpy's entrywise operations and sums and scipy's sparse products (loops in IEEE 754 double precision,
with or without fused multiply-add, which has one rounding error instead of two), and the two compiled
loops of p1_kernels.c (matrix product, Cholesky factorisation) with the textbook error bounds.  BLAS and LAPACK are used only for guesses
(the quadratic form P, approximate eigenvectors, a quick test before the real one).

Error constants (u = 2^-53, gam(n) = n u/(1-n u), all norms are operator norms unless marked F):
 (E1) polarisation vectors a, b of a mode: every component has an absolute error <= 8u, so each vector <= 14u.
 (E2) a 4x4 block of the operator consists of numbers v.(k x (u_q x w)), v,w in {a,b}: 12 elementary products with sum of moduli
      <= sqrt2 sqrt2 |k||u_q| = sqrt2 |k|, at most 12 rounding errors each, two parts: <= 25u|k|; from (E1) <= 28u|k|/sqrt2 <= 20u|k|.
      Total <= 60u|k|.  A row or column has at most 6*4 = 24 entries: norm error <= 24*60u sqrt(Km) = 1.6e-13 sqrt(Km).  Used: 24e-13 sqrt(Km).
 (E3) symmetry projector on one orbit (at most 24 pairs +-k, size <= 96, rank r <= 12): sum of 24 weighted block permutations, sum of the
      weights <= 3, error <= 3*224u = 7.5e-14; evaluating |Pi U - U|_F and |U^T U - 1|_F: <= 2 gam(97) r <= 2.6e-13.  Together < 5e-13 (added).
 (E4) eb = |Pi U-U|_F + |U^T U-1|_F + 5e-13.  The polar factor W of Pi U is an exact orthonormal basis and |U-W| <= eb(1+eb), so
      |U^T A U - W^T A W| <= 2.0001 eb |A|.  Used: 2.2 eb |A|, |A| <= 6 sqrt(Km)/sqrt2.
 (E5) sparse triple product: at most 24+96+2 operations for an entry: gam(122); used gam(300) with | |U|^T|A||U| | <= sqrt(row sum * column sum).
usage: p1_float.py LIST.jsonl PART/PARTS OUT.log"""
import sys, os, json, time, itertools, ctypes
import numpy as np, scipy.linalg as sl, scipy.sparse as sp, scipy.sparse.linalg as sla
u53=2.0**-53; S2=1.4142135623730952                                          # S2 >= sqrt 2
gam=lambda n: n*u53/(1-n*u53)*1.0000001
KER=ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'p1_kernels.so')); D=ctypes.POINTER(ctypes.c_double); LG=ctypes.c_long
KER.mul.argtypes=[LG,LG,LG,D,D,D]; KER.mul.restype=None; KER.chol.argtypes=[LG,D]; KER.chol.restype=ctypes.c_int; ptr=lambda X: X.ctypes.data_as(D)
def mul(X,Y):
    X=np.ascontiguousarray(X,float); Y=np.ascontiguousarray(Y,float); Z=np.empty((X.shape[0],Y.shape[1])); assert X.shape[1]==Y.shape[0]
    KER.mul(X.shape[0],X.shape[1],Y.shape[1],ptr(X),ptr(Y),ptr(Z)); return Z
QUICK=True
nf=lambda X: float(np.sqrt((X*X).sum()))*1.000001                            # upper bound of the Frobenius norm
def nabs(X): a=abs(X); return float(np.sqrt(a.sum(0).max()*a.sum(1).max()))*1.000001        # upper bound of | |X| |
def exceeds(H,x):
    """proof that the smallest eigenvalue of the symmetric matrix of doubles H is >= x: the Cholesky factorisation of H - (x + gam tr H) runs through.
    (Success for B gives L L^T = B + E, |E| <= gam(n+1)/(1-gam(n+1)) tr B; one more u tr H for the subtraction on the diagonal.)"""
    n=len(H); d=np.diag(H); tr=float(abs(d).sum()); B=np.array(H,dtype=float,order='C'); B[np.arange(n),np.arange(n)]=d-(x+gam(n+4)*tr*1.01)*1.01
    if QUICK:
        try: sl.cholesky(B,lower=True,check_finite=False)                     # quick test only, saves time for hopeless candidates
        except sl.LinAlgError: return False
    return KER.chol(n,ptr(B))==1
realform=lambda S,G: np.block([[S,-G],[G,S]])
# ---------------- the operator in floating symmetry-adapted coordinates, with an error bound ----------------
FLOWS=dict(abc=(1.,1.,1.),reversed=(-1.,-1.,-1.),planar=(0.,0.,1.)); DIM=dict(I=1,II=1,III=2,IV=3,V=3)
def uhat(f):
    W={}
    for j in range(3):
        for s in (1,-1): q=[0,0,0]; q[j]=s; v=np.zeros(3,complex); v[(j+1)%3]+=-.5j*s; v[(j+2)%3]+=.5; W[tuple(q)]=f[j]*v
    return W
class Space:
    """modes 0<|k|^2<=Km, one k of every pair +-k; coordinates sqrt2 (a cos, a sin, b cos, b sin)(k.x)"""
    def __init__(s,Km,UH):
        s.Km=Km; s.UH=UH; n=int(np.sqrt(Km)+1e-9); r=np.arange(-n,n+1); g=np.array(np.meshgrid(r,r,r,indexing='ij')).reshape(3,-1).T; k2=(g**2).sum(1)
        pos=(g[:,0]>0)|((g[:,0]==0)&((g[:,1]>0)|((g[:,1]==0)&(g[:,2]>0)))); sel=pos&(k2<=Km); g=g[sel]; k2=k2[sel]; o=np.lexsort((g[:,2],g[:,1],g[:,0],k2)); s.K=g[o]; s.k2=k2[o]; s.N=len(o)
        L=2*n+3; s.look=-np.ones((L,L,L),int); s.off=n+1; s.look[tuple((s.K+s.off).T)]=np.arange(s.N)
        kk=s.K.astype(float); e=np.eye(3)[np.argmin(abs(kk),axis=1)]; a=np.cross(kk,e); a/=np.sqrt((a*a).sum(1))[:,None]; b=np.cross(kk,a)/np.sqrt(s.k2)[:,None]; s.PO=np.stack([a,b],1)
    def find(s,k): i=s.look[tuple((k+s.off).T)]; j=s.look[tuple((s.off-k).T)]; return np.where(i>=0,i,j),i<0
    def realblocks(s,G,cj):
        T=np.zeros((len(G),4,4))
        for a in range(2):
            for c in range(2):
                for sr,w in ((0,1),(1,-1j)): z=G[:,a,c]*w; z=np.where(cj,np.conj(z),z); T[:,2*a,2*c+sr]=z.real; T[:,2*a+1,2*c+sr]=-z.imag
        return T
    def advect(s):
        R=[];C=[];V=[]; I4,J4=np.meshgrid(range(4),range(4),indexing='ij')
        for q,uq in s.UH.items():
            k=s.K+np.array(q); i,cj=s.find(k); j=np.nonzero(i>=0)[0]; i=i[j]; cj=cj[j]; kv=k[j].astype(float); G=np.zeros((len(j),2,2),complex)
            for c in range(2): G[:,:,c]=(s.PO[i]*(1j*np.cross(kv,np.cross(uq[None],s.PO[j][:,c])))[:,None,:]).sum(2)
            T=s.realblocks(G,cj); R.append((4*i[:,None,None]+I4).ravel()); C.append((4*j[:,None,None]+J4).ravel()); V.append(T.ravel())
        return sp.csr_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(4*s.N,4*s.N))
def det3(R): return int(R[0][0]*(R[1][1]*R[2][2]-R[1][2]*R[2][1])-R[0][1]*(R[1][0]*R[2][2]-R[1][2]*R[2][0])+R[0][2]*(R[1][0]*R[2][1]-R[1][1]*R[2][0]))   # integers
def group(UH):
    G=[]
    for p in itertools.permutations(range(3)):
        for sg in itertools.product((1,-1),repeat=3):
            R=np.zeros((3,3),int); R[range(3),p]=sg
            if det3(R)!=1: continue
            for t in itertools.product(range(4),repeat=3):
                if all(abs((-1j)**(int(R@np.array(q)@np.array(t))%4)*(R*v).sum(1)-UH[tuple(int(x) for x in R@np.array(q))]).max()<1e-12 for q,v in UH.items()): G.append((R,np.array(t),det3(abs(R))))
    return G
O2=np.array([[1,-1,0],[1,1,-2]],float)/np.sqrt([[2.],[6.]])
def rho11(R,s,nm): return {'I':1.,'II':s,'III':(O2[0][:,None]*abs(R)*O2[0]).sum(),'IV':R[0,0],'V':s*R[0,0]}[nm]
class Class:
    def __init__(s,Km,nm,flow='abc'):
        UH=uhat(FLOWS[flow]); S=Space(Km,UH); s.Km=Km; A=S.advect(); nA=6/S2*np.sqrt(Km)*1.000001
        if nm=='all': s.A=A.toarray(); s.sh=np.repeat(S.k2,4).astype(float); s.eA=24e-13*np.sqrt(Km)*1.01; return
        G=group(UH); assert len(G)==24; seen=np.zeros(S.N,bool); d=DIM[nm]; cols=[];rows=[];vals=[];nc=0;sh=[];eb=0.
        for i0 in range(S.N):
            if seen[i0]: continue
            m=np.array(sorted({int(S.find((R@S.K[i0])[None])[0][0]) for R,_,_ in G})); seen[m]=True; n=4*len(m); PR=np.zeros((n,n)); loc={int(x):j for j,x in enumerate(m)}
            for R,t,sg in G:
                w=rho11(R,sg,nm)*d/24
                if w==0: continue
                kt=S.K[m]@R.T; i,cj=S.find(kt); ph=np.array([1,-1j,-1,1j])[(kt@t)%4]; T=w*S.realblocks(ph[:,None,None]*np.einsum('mad,de,mce->mac',S.PO[i],R.astype(float),S.PO[m]),cj)
                for j,ii in enumerate(i): a=4*loc[int(ii)]; PR[a:a+4,4*j:4*j+4]+=T[j]
            r=int(round(np.trace(PR))); assert abs(np.trace(PR)-r)<1e-9 and r<=12 and n<=96
            if r==0: continue
            W=np.linalg.eigh((PR+PR.T)/2)[1][:,n-r:].copy(); eb=max(eb,nf(mul(PR,W)-W)+nf(mul(W.T,W)-np.eye(r))+5e-13)            # (E3)
            g=(4*m[:,None]+np.arange(4)).ravel(); rows.append(np.repeat(g,r)); cols.append(np.tile(np.arange(nc,nc+r),n)); vals.append(W.ravel()); nc+=r; sh+=[int(S.k2[m[0]])]*r
        W=sp.csr_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(4*S.N,nc)); aW=abs(W); ab=aW.T@(abs(A)@aW)
        nab=float(np.sqrt(ab.sum(0).max()*ab.sum(1).max())); s.A=(W.T@(A@W)).toarray(); s.sh=np.array(sh,float); s.eA=(2.2*eb*nA+24e-13*np.sqrt(Km)*1.01+gam(300)*nab)*1.01     # (E2)-(E5)
def up(Kp): return int(np.ceil((np.sqrt(Kp)+1)**2-1e-9))
# ---------------- the certificate ----------------
def check(C,P,Kp,etas,gs):
    """2 herm((1+P)(A - eta k^2 - g)) + 2 sqrt2 shell < 0 at all given eta (complex: P Hermitian) and g, and the tail condition"""
    Km=up(Kp); sh=C.sh; m=int((sh<=Km).sum()); p=len(P); assert p==int((sh<=Kp).sum()) and np.sqrt(Km)>=np.sqrt(Kp)+1-1e-12 and Km<=C.Km
    sh=sh[:m]; shell=(np.sqrt(sh)>np.sqrt(Km)-1-1e-9).astype(float); cx=np.iscomplexobj(P); A=C.A[:m,:m]; dg=np.arange(m)
    if not 2*min(z.real for z in etas)*(Km+1)+2*min(gs)>4*S2*1.000001: return False
    Pr=P.real.copy(); Pi=P.imag.copy() if cx else None; nP=nf(abs(P)); X0=A.copy(); X0[:p]+=mul(Pr,A[:p]); Y0=mul(Pi,A[:p]) if cx else None; nA=nabs(A)
    for z in etas:
        for g in gs:
            d=z.real*sh+g; di=z.imag*sh; S=X0.copy(); S[dg,dg]-=d; S[:p,:p]-=Pr*d[:p]-(Pi*di[:p] if cx else 0); S=S+S.T; S[dg,dg]+=2*S2*shell; Dm=(abs(z)*Km+abs(g))*1.000001
            eM=(2*((1+nP)*C.eA+(2 if cx else 1)*gam(p+12)*(1+nP)*(nA+Dm))+1e-14)*1.0001        # at most p+11 operations per entry of the sum
            if cx: G=np.zeros((m,m)); G[:p]=Y0; G[dg,dg]-=di; G[:p,:p]-=Pr*di[:p]+Pi*d[:p]; G=G-G.T; S=realform(S,G)
            if not exceeds(np.negative(S,out=S),eM): return False
    return True
def inertia(P):
    """number of negative directions of 1+P, proved; None if not decided"""
    p=len(P); cx=np.iscomplexobj(P); ev,V=np.linalg.eigh(P+np.eye(p)); n=int((ev<0).sum()); V=V[:,:n]; Q=realform(P.real,P.imag) if cx else P.copy(); N=len(Q); Q[np.arange(N),np.arange(N)]+=1.; tol=2*u53*nf(Q)
    if n:
        v=np.block([[V.real,-V.imag],[V.imag,V.real]]) if cx else V.copy(); G=-mul(v.T,mul(Q,v)); G=(G+G.T)/2
        if not exceeds(G,3*gam(N+6)*nf(v)**2*nf(Q)): return None                                  # Q < 0 on the span of n vectors
        s=v*np.sqrt(2*abs(ev[0])+1); Q=Q+mul(s,s.T); tol+=2*u53*nf(Q)+2*gam(s.shape[1]+4)*nf(s)**2
    return n if exceeds(Q,tol) else None                                                          # Q > 0 on the complement
# ---------------- guesses (nothing here is trusted) ----------------
def slow(L,thr,k=20):
    p=len(L); I=np.eye(p); cx=np.iscomplexobj(L); lu=sl.lu_factor(L-.2*I,check_finite=False); k=min(k,p-3)
    op=lambda tr: sla.LinearOperator((p,p),matvec=lambda x: sl.lu_solve(lu,x,trans=tr,check_finite=False),dtype=L.dtype)
    mu,VR=sla.eigs(op(0),k=k,v0=np.ones(p),tol=1e-14); nu,VL=sla.eigs(op(2 if cx else 1),k=k,v0=np.ones(p),tol=1e-14); ev=.2+1/mu; el=.2+1/nu; o=[]
    for j in np.nonzero(ev.real>-thr)[0]: l=VL[:,int(np.argmin(abs(el-np.conj(ev[j]))))]; r=VR[:,j]; o.append((ev[j],l/np.conj(l.conj()@r),r))
    return o
def smith(L,Ps,w):
    I=np.eye(len(L)); Z=np.linalg.solve(2*I-L,Ps); T=Ps@(4*Z-Ps); X=4*(Z.conj().T*w)@Z; del Z     # doubling for L^* X + X L = -Ps^* w Ps
    for _ in range(16):
        d=T.conj().T@X@T; X+=d; T=T@T
        if np.linalg.norm(d)<1e-13*np.linalg.norm(X): break
    return Ps.conj().T@(X+I)@Ps
def findP(L,w,al,thr,sign=None):
    Pc=np.zeros(L.shape,L.dtype); E=Pc.copy(); part=(lambda z: z) if np.iscomplexobj(L) else np.real
    for lam,l,r in slow(L,thr): Pc+=part(np.outer(r,l.conj())); E+=(-np.sign(lam.real) if sign is None else sign)*al*part(np.outer(l,l.conj()))/np.vdot(l,l).real
    X=smith(L,np.eye(len(L))-Pc,w)+E-np.eye(len(L)); return (X+X.conj().T)/2
def findW(L,w,al,thr):
    """not symmetric: the skew form Im(conj z(X) z(B)) on the slow pair"""
    Pc=np.zeros(L.shape); E=Pc.copy(); ev,VL,VR=sl.eig(L,left=True)
    for j in np.nonzero(ev.real>-thr)[0]:
        l=VL[:,j]; r=VR[:,j]; l=l/np.conj(l.conj()@r); Pc+=np.outer(r,l.conj()).real; no=np.vdot(l,l).real
        E+=.5*al*np.sign(ev[j].imag)*np.outer(l.conj(),l).imag/no if abs(ev[j].imag)>1e-9 else -np.sign(ev[j].real)*abs(al)*np.outer(l,l.conj()).real/no
    return smith(L,np.eye(len(L))-Pc,w)+E-np.eye(len(L))
CL={}
def cls(nm,Km,flow):
    if (nm,flow) not in CL or CL[nm,flow].Km<Km: CL.pop((nm,flow),None); CL[nm,flow]=Class(Km,nm,flow)
    return CL[nm,flow]
def one(r):
    kd,nm,flow,K0=r['kind'],r['cls'],r.get('flow','abc'),r['Kp']; res=None; C=cls(nm,up(K0),flow); p=int((C.sh<=K0).sum()); sh=C.sh[:p]; pt=kd=='cover' and r['Ra']==r['Rb']
    if kd=='cover': etas=[1/r['Ra']] if pt else [1/r['Rb'],1/r['Ra']]; gs=[r['g']]; e0=1/(r['Ra']+.6*(r['Rb']-r['Ra'])); par=[(3.2,10,.06),(3.2,40,.06),(3.2,60,.06),(3.2,200,.06),(3.2,300,.06)] if pt else [(2.9,3,.25),(2.9,30,.25),(2.9,10,.25),(3.2,30,.1),(2.9,100,.25),(3.2,10,.06)]
    elif kd=='rectc': etas=[complex(a,b) for a in (r['e1'],r['e2']) for b in (r['h1'],r['h2'])]; gs=[r['g']]; e0=complex(sum(etas)/4); par=[(2.9,6,.25),(2.9,20,.25)]
    else: etas=[r['e1'],r['e2']]; gs=[r['g1'],r['g2']]; e0=(r['e1']+r['e2'])/2; par=[(c,al*s,t) for c,al,t in ((2.9,3,.15),(2.9,10,.15),(3.2,30,.1)) for s in (1,-1)]
    for c,al,thr in par:
        w=np.maximum(0.,c-2*np.real(e0)*sh); L=C.A[:p,:p]-np.diag(e0*sh+(0 if kd=='rectc' else sum(gs)/len(gs)))
        P=findP(L,w,al,thr,-1 if r['n'] else 1) if kd=='rectc' else findW(L,w,al,thr) if kd=='nonreal' else findP(L,w,al,thr)
        if not check(C,P,K0,etas,gs): res="no certificate"; continue
        if kd=='nonreal': return [(True,"ok",K0)]
        res=inertia(P)
        if res is not None: return [(res==r['n'],(res,),K0)]
        res="inertia"
    return [(False,res,K0)]
def main():
    fi,part,fo=sys.argv[1:4]; a,b=map(int,part.split('/')); rows=[json.loads(l) for l in open(fi)]; rows=[(i,r) for i,r in enumerate(rows) if r['kind']!='mono'][a::b]
    ok=bad=0; t0=time.time(); f=open(fo,'w'); say=lambda **d: print(json.dumps(d),file=f,flush=True); say(START=time.ctime(),list=os.path.basename(fi),part=part)
    for i,r in sorted(rows,key=lambda x:(x[1]['cls'],-x[1]['Kp'])):
        t=time.time(); g,res,K=one(r)[0]; ok+=g; bad+=not g; say(accepted=bool(g),index=i,statement=r,Kp=K,found=None if g else str(res),sec=round(time.time()-t,1))
    say(RESULT="p1_float",list=os.path.basename(fi),part=part,accepted=ok,refused=bad,sec=round(time.time()-t0,1),END=time.ctime())
if __name__=="__main__": main()
