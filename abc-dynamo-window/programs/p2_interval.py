"""Program 2: interval arithmetic.  The mathematical parts share no code with program 1; the function main() (reads the list,
writes the log) is the same text in both.

Proves the statements of a list (one JSON object per line) about L_eta B = curl(u x B) + eta Lap B on one symmetry class:
  cover   : eta = 1/R, R in [Ra,Rb]:              exactly n eigenvalues with real part > g, none with real part = g
  rectc   : eta in [e1,e2] x i[h1,h2] (complex):  the same
  nonreal : eta in [e1,e2] real:                  no real eigenvalue in [g1,g2]
What is trusted: exact integers and fractions; entrywise +,-,*,/,sqrt and sums of numpy in IEEE 754 double precision, each with an
explicit allowance (a fused multiply-add has one rounding error instead of two and is covered); matrix products by Arb ball arithmetic (python-flint, 64 bits).  Every use of BLAS or LAPACK (the quadratic form P,
the approximate Cholesky factor, approximate eigenvectors) only produces a guess that is then checked with trusted operations.
usage: p2_interval.py LIST.jsonl PART/PARTS OUT.log"""
import sys, os, json, time, math
from array import array
import numpy as np, scipy.linalg as sl, scipy.sparse as sp, scipy.sparse.linalg as sla
from fractions import Fraction as Fr
from flint import arb_mat, ctx
ctx.prec=64; ctx.threads=int(os.environ.get('THREADS','1'))
U=2.0**-53; F=lambda x: Fr(repr(x)) if not isinstance(x,Fr) else x; block=lambda n: 512 if n<=1000 else 256
FLOWS=dict(abc=(1,1,1),reversed=(-1,-1,-1),planar=(0,0,1))        # amplitudes of the x-, y-, z-wave (0,sin x,cos x),(cos y,0,sin y),(sin z,cos z,0)
# ---------------- trusted: products and positive definiteness ----------------
def am(X): return arb_mat(X.shape[0],X.shape[1],X.ravel().tolist())          # doubles go in exactly
def midrad(Z,shape):
    e=Z.entries(); m=np.array([float(x) for x in e]).reshape(shape); r=np.array([float(x.rad()) for x in e]).reshape(shape)
    return m, r*(1+1e-14)+abs(m)*(4*U)+1e-300                                # midpoint rounded to double: covered by 4U|m|
def mul(X,Y):
    """X Y for two matrices of doubles: midpoint and radius"""
    n,m=X.shape[0],Y.shape[1]; M=np.empty((n,m)); R=np.empty((n,m)); BL=block(X.shape[1])
    for i in range(0,n,BL):
        a=am(X[i:i+BL])
        for j in range(0,m,BL): s=(min(BL,n-i),min(BL,m-j)); M[i:i+BL,j:j+BL],R[i:i+BL,j:j+BL]=midrad(a*am(Y[:,j:j+BL]),s)
    return M,R
def rows(X): return abs(X).sum(1)*(1+2*len(X)*U)+1e-300                     # upper bounds of the row sums of |X|
def pos(M,rho):
    """every symmetric matrix that differs from the symmetric M by a symmetric matrix with absolute row sums <= rho is positive definite.
    L is a guess.  With B = M - shift on the diagonal and E = B - L L^T:  M = shift + L L^T + E >= shift - |E|_inf.
    Returns the proved lower bound of the spectrum, or None.  The diagonal of M is overwritten."""
    n=len(M); big=float(rows(M).max()); d=np.diag(M).copy(); dg=np.arange(n); BL=block(n)
    for fac in (40.,1500.):
        al=2*rho+fac*big*U; b=d-al; M[dg,dg]=b
        try: L=sl.cholesky(M,lower=True,check_finite=False)
        except sl.LinAlgError: return None
        rs=np.zeros(n)
        for j in range(0,n,BL):
            je=min(j+BL,n); T=am(np.tril(L[j:je,:je],j)); lt=T.transpose()          # np.tril: L may have rubbish above the diagonal
            for i in range(j,n,BL):
                ie=min(i+BL,n); m,r=midrad(am(M[i:ie,j:je])-(T if i==j else am(L[i:ie,:je]))*lt,(ie-i,je-j)); a=abs(m)+r; rs[i:ie]+=a.sum(1)
                if i!=j: rs[j:je]+=a.sum(0)
        low=al-2*U*float(abs(b).max())-float(rs.max())*(1+4*n*U)-rho
        if low*(1-8*U)>0: return low
    return None
def realform(S,G): return np.block([[S,-G],[G,S]])                           # Hermitian S+iG <-> real symmetric matrix of twice the size
def inertia(P):
    """number of negative directions of 1+P (P Hermitian or real symmetric), proved; None if not decided"""
    p=len(P); cx=np.iscomplexobj(P); ev,V=np.linalg.eigh(P+np.eye(p)); n=int((ev<0).sum()); V=V[:,:n]
    Q=(realform(P.real,P.imag) if cx else P.copy()); N=len(Q); dg=np.arange(N); Q[dg,dg]+=1.; dr=2*U*(abs(Q[dg,dg])+1.); rho=dr.copy()
    if n:
        v=np.block([[V.real,-V.imag],[V.imag,V.real]]) if cx else V.copy(); k=v.shape[1]; qv,rq=mul(Q,v); rq=rq+dr[:,None]*abs(v)*(1+1e-10)
        w,rw=mul(v.T.copy(),qv); rw=rw+np.stack([(abs(v[:,a])[:,None]*rq).sum(0) for a in range(k)])*(1+1e-10)
        W=-(w+w.T)/2; rw=(rw+rw.T)+4*U*abs(W)
        if pos(W,float(rows(rw).max())) is None: return None                 # Q < 0 on an n-dimensional space
        s=v*math.sqrt(2*abs(ev[0])+1); M,r=mul(s,s.T.copy()); M=(M+M.T)/2; Q=Q+M; rho=rho+rows(r)+rows(r.T)+4*U*(rows(Q)+rows(M)); del M,r
    return n if pos(Q,float(rho.max())*(1+1e-10)) is not None else None      # Q > 0 on the complement of the columns of s
# ---------------- exact symmetry-adapted basis, integers only ----------------
s4=[0,1,0,-1]; c4=[1,0,-1,0]; IPOW=[1,-1j,-1,1j]; DIM=dict(I=1,II=1,III=2,IV=3,V=3,all=1)
def uval(x,f): return (f[2]*s4[x[2]%4]+f[1]*c4[x[1]%4],f[0]*s4[x[0]%4]+f[2]*c4[x[2]%4],f[1]*s4[x[1]%4]+f[0]*c4[x[0]%4])
def ap(R,v): return tuple(e*v[a] for a,e in R)
def rotations():
    for a in range(3):
        for b in range(3):
            if b==a: continue
            c=3-a-b; par=1 if (a,b,c) in ((0,1,2),(1,2,0),(2,0,1)) else -1
            for ea in (1,-1):
                for eb in (1,-1): yield ((a,ea),(b,eb),(c,par*ea*eb)),par
def group(f):
    """rotations A and shifts t (in units of pi/2) with u(Ax+t) = A u(x); u is a trigonometric polynomial of degree 1, so the grid decides"""
    G=[]; grid=[(i,j,k) for i in range(4) for j in range(4) for k in range(4)]
    for R,par in rotations():
        for t in grid:
            if all(uval(tuple(p+q for p,q in zip(ap(R,x),t)),f)==ap(R,uval(x,f)) for x in grid): G.append((R,t,par))
    return G
def rho1(R,par,nm):
    if nm in('I','all'): return [1]
    if nm=='II': return [par]
    M=[[0]*3 for _ in range(3)]
    for i,(a,e) in enumerate(R): M[i][a]=e
    if nm in('IV','V'): f=1 if nm=='IV' else par; return [f*x for x in M[0]]
    w=[abs(M[0][j])-abs(M[1][j]) for j in range(3)]; return [w[0]-w[1],w[0]+w[1]-2*w[2]]
class Model:
    """columns: integer vectors x (field = sum x_{k,d} e_d e^{ikx}), pairwise orthogonal, squared lengths G; N = 2 x^* K x' exact integers"""
    def __init__(s,Km,nm,flow='abc'):
        f=FLOWS[flow]; GR=group(f); s.order=len(GR)
        if nm=='all': GR=[g for g in GR if g[0]==((0,1),(1,1),(2,1)) and g[1]==(0,0,0)]
        assert len(GR)==(1 if nm=='all' else 24)
        n=math.isqrt(Km); M=[(a,b,c) for a in range(-n,n+1) for b in range(-n,n+1) for c in range(-n,n+1) if 0<a*a+b*b+c*c<=Km]
        M.sort(key=lambda k:(k[0]**2+k[1]**2+k[2]**2,k)); s.ix={k:i for i,k in enumerate(M)}; s.nmod=len(M); s.Km=Km; done=set(); R_=[];C_=[];V_=[]; s.k2=[]; s.G=[]; nc=0
        cr=lambda a,b:(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
        for k0 in M:
            if k0 in done: continue
            im=[]
            for R,t,par in GR:
                k=ap(R,k0); done.add(k); done.add(tuple(-x for x in k)); im.append((R,k,IPOW[(k[0]*t[0]+k[1]*t[1]+k[2]*t[2])%4],rho1(R,par,nm)))
            j=min(range(3),key=lambda i:abs(k0[i])); e=[0,0,0]; e[j]=1
            a=cr(k0,e); ga=math.gcd(*a); a=tuple(x//ga for x in a); b=cr(k0,a); gb=math.gcd(*b); b=tuple(x//gb for x in b); basis=[]
            for jj in range(DIM[nm]):
                for v in (a,b):
                    for ph in (1,1j):
                        g={}
                        for R,k,q,r in im:
                            if r[jj]==0: continue
                            w=ap(R,v); z=complex(r[jj]*q*ph); mk=tuple(-x for x in k)
                            for kk,zz in ((k,z),(mk,z.conjugate())): old=g.get(kk,(0,0,0)); g[kk]=tuple(o+zz*x for o,x in zip(old,w))
                        x={}
                        for kk,vv in g.items():
                            for d in range(3):
                                zc=complex(vv[d])
                                if zc!=0: x[(kk,d)]=(int(zc.real),int(zc.imag))
                        for y,gy in basis:                                  # Gram-Schmidt in integers
                            ip=sum(x[q][0]*y[q][0]+x[q][1]*y[q][1] for q in x if q in y)
                            if ip: x={q:(gy*x.get(q,(0,0))[0]-ip*y.get(q,(0,0))[0],gy*x.get(q,(0,0))[1]-ip*y.get(q,(0,0))[1]) for q in set(x)|set(y)}
                        x={q:z for q,z in x.items() if z!=(0,0)}
                        if x:
                            g0=0
                            for z in x.values(): g0=math.gcd(g0,z[0],z[1])
                            x={q:(z[0]//g0,z[1]//g0) for q,z in x.items()}; basis.append((x,sum(z[0]**2+z[1]**2 for z in x.values())))
            for x,g in basis:
                for (kk,d),z in x.items(): R_.append(3*s.ix[kk]+d); C_.append(nc); V_.append(complex(*z))
                s.k2.append(sum(q*q for q in k0)); s.G.append(g); nc+=1
        s.n=nc; s.k2=np.array(s.k2); E=sp.csr_matrix((V_,(R_,C_)),shape=(3*s.nmod,nc)); R_=array('q'); C_=array('q'); Vr=array('d'); Vi=array('d')
        for kp,j in s.ix.items():                                          # K = twice the operator B -> i k x (u_q x B): Gaussian integers
            for ax in range(3):
                if not f[ax]: continue
                for sgn in (1,-1):
                    k=list(kp); k[ax]+=sgn; i=s.ix.get(tuple(k))
                    if i is None: continue
                    W=[0,0,0]; W[(ax+1)%3]=-1j*sgn*f[ax]; W[(ax+2)%3]=f[ax]; kW=sum(p*q for p,q in zip(k,W))      # W = 2 u_q
                    for d in range(3):
                        for c in range(3):
                            z=1j*(W[d]*k[c]-(kW if c==d else 0))
                            if z!=0: R_.append(3*i+d); C_.append(3*j+c); Vr.append(complex(z).real); Vi.append(complex(z).imag)
        V_=np.array(Vr)+1j*np.array(Vi); K=sp.csr_matrix((V_,(np.array(R_),np.array(C_))),shape=(3*s.nmod,3*s.nmod)); N=(E.conj().T@(K@E)).tocsr(); big=(abs(E).T@(abs(K)@abs(E))).max()
        assert big<2**52 and abs(N.imag).max()==0 and np.all(N.data.real==np.round(N.data.real)); s.N=N.real.tocsr()          # exact: all partial sums < 2^53
    def matrix(s,m):
        """entries N_ij/(2 sqrt(G_i G_j)) in double precision, relative error below 8U"""
        g=np.array(s.G[:m],float); return s.N[:m,:m].toarray()/2/np.sqrt(np.outer(g,g))
# ---------------- the certificate ----------------
def kmof(Kp):
    Km=math.isqrt(4*Kp)+Kp+1
    while (Km-Kp-1)**2<4*Kp: Km+=1
    return Km                                                              # (sqrt Kp + 1)^2 <= Km
def prove(Mo,re,im,gs,Kp,P,count=True):
    """2 herm((1+P)(A - eta k^2 - g)) + 2 sqrt2 shell < 0 at all corners eta in re x im, g in gs, and the tail condition"""
    Km=kmof(Kp); t=2*min(re)*(Km+1)+2*min(gs)
    if Km>Mo.Km: return "Km"
    if not (t>0 and t*t>32): return "tail"
    p=int((Mo.k2<=Kp).sum()); m=int((Mo.k2<=Km).sum()); kk=[int(k) for k in Mo.k2[:m]]; k2=np.array(kk,float); cx=np.iscomplexobj(P)
    sh=np.array([not (k<=Km+1 and (Km+1-k)**2>=4*Km) for k in kk]); A=Mo.matrix(m); PC=P if cx else P.astype(float); dg=np.arange(m)
    H0=A.astype(PC.dtype); H0[:p]+=PC@A[:p]                                   # guess: skip hopeless forms before the expensive part
    corners=[(e,h,g) for e in sorted(set(re)) for h in sorted(set(im)) for g in sorted(set(gs))]
    for e,h,g in corners:
        d=(complex(float(e),float(h)) if cx else float(e))*k2+float(g); X=H0.copy(); X[dg,dg]-=d; X[:p,:p]-=PC*d[:p]; X=-(X+X.conj().T); X[dg,dg]-=2*2**.5*sh
        try: sl.cholesky(X,lower=True,check_finite=False,overwrite_a=True)
        except sl.LinAlgError: return "indefinite"
    del H0,X
    Pr=PC.real.copy() if cx else PC; Pi=PC.imag.copy() if cx else None; cn=np.sqrt((A*A).sum(0))*(1+1e-10); pad=lambda v: np.concatenate([v,np.zeros(m-p)])
    A1=A[:p].copy()
    def PA(Q): M,R=mul(Q,A1); return M,R+8.1*U*np.outer(np.sqrt((Q*Q).sum(1))*(1+1e-10),cn)       # Cauchy-Schwarz for |Q| |dA|
    # radii enter only through row sums; a matrix T of radii of X gives rows(T)+rows(T^T) for X+X^T.  sums(T) is this vector for a p x m matrix T
    sums=lambda T: pad(rows(T))+(rows(T.T) if T.shape[1]==m else pad(rows(T.T)))
    M,R=PA(Pr); r0=8*U*(rows(A)+rows(A.T))+sums(R)+4*U*(sums(A1)+sums(M)); A[:p]+=M; Xr=A; del M,R
    if cx: Xi,R=PA(Pi); q0=sums(R); del R
    worst=np.inf
    for e,h,g in corners:
        er,eh,gg=float(e),float(h),float(g); dr=er*k2+gg; ar=abs(er)*k2+abs(gg); di=eh*k2; ai=abs(di); S=Xr.copy(); rho=r0+24*U*(ar+abs(Xr[dg,dg])); S[dg,dg]-=dr
        W=Pr*dr[:p]
        if cx: W-=Pi*di[:p]
        S[:p,:p]-=W; del W; rho=rho+12*U*(sums(abs(Pr)*ar[:p])+sums(S[:p,:p])+(sums(abs(Pi)*ai[:p]) if cx else 0)); S=-(S+S.T); S[dg,dg]-=2.8284271247461903*sh; rho=rho*(1+1e-10)+1e-15+8*U*rows(S)
        if cx:
            G=np.zeros((m,m)); G[:p]=Xi; G[dg,dg]-=di; G[:p,:p]-=Pr*di[:p]+Pi*dr[:p]
            q=q0+24*U*ai+16*U*(sums(abs(Pr)*ai[:p])+sums(abs(Pi)*ar[:p])+sums(Xi[:,:p])+sums(G[:p,:p])); G=-(G-G.T); rho=rho+q*(1+1e-10)+4*U*rows(G); S=realform(S,G); del G
        y=pos(S,float(rho.max())*(1+1e-10)); del S
        if y is None: return "indefinite"
        worst=min(worst,y)
    if not count: return (None,worst)
    n=inertia(P); return "inertia" if n is None else (n,worst)
# ---------------- guesses for the quadratic form (nothing here is trusted) ----------------
def form(L,w,al,thr,sign=None):
    """energy of the fast part, summed along the orbit, and signed squares of the slow modes (sign None: minus the sign of Re lam)"""
    p=len(L)
    if p<=700: lam,V=np.linalg.eig(L); mu,Y=np.linalg.eig(L.conj().T)
    else: lam,V=sla.eigs(sp.csr_matrix(L),k=20,sigma=.15,v0=np.ones(p)); mu,Y=sla.eigs(sp.csr_matrix(L.conj().T),k=20,sigma=.15,v0=np.ones(p))
    cx=np.iscomplexobj(L); S=np.eye(p,dtype=L.dtype); E=np.zeros((p,p),L.dtype); part=(lambda z: z) if cx else np.real
    for j in np.nonzero(lam.real>-thr)[0]:
        y=Y[:,int(np.argmin(abs(mu-lam[j].conj())))]; S-=part(np.outer(V[:,j],y.conj())/np.vdot(y,V[:,j])); E+=(-np.sign(lam[j].real) if sign is None else sign)*al*part(np.outer(y,y.conj()))/np.vdot(y,y).real
    del V,Y
    J=np.linalg.solve(1.5*np.eye(p)-L,S); B=S@(3*J-S); X=3*(J.conj().T*w)@J
    for _ in range(60):
        Y=B.conj().T@X@B; X=X+Y; B=B@B
        if not abs(Y).max()>1e-14*abs(X).max(): break
    del J,B,Y; X=S.conj().T@(X+np.eye(p))@S+E-np.eye(p); return (X+X.conj().T)/2
def skew(L,w,al,thr):
    """for nonreal: a b^T - b a^T on the slow pair a+ib instead of the signed squares"""
    p=len(L); lam,V=np.linalg.eig(L); mu,Y=np.linalg.eig(L.T); S=np.eye(p); E=np.zeros((p,p))
    for j in np.nonzero(lam.real>-thr)[0]:
        y=Y[:,int(np.argmin(abs(mu-lam[j])))]; S-=np.real(np.outer(V[:,j],y/(y@V[:,j])))
        if lam[j].imag>0: a,b=y.real,y.imag; E+=al*(np.outer(a,b)-np.outer(b,a))/np.vdot(y,y).real
    X=sl.solve_continuous_lyapunov(L.T,-(S.T*w)@S); return S.T@(X+np.eye(p))@S+E-np.eye(p)
MODELS={}
def model(nm,Kp,flow):
    K=kmof(Kp); q=(nm,flow)
    if q not in MODELS or MODELS[q].Km<K: MODELS[q]=Model(K,nm,flow)
    return MODELS[q]
def one(r,dep=0):
    """proves the statement as a whole, or in halves"""
    kd,nm,flow,K0=r['kind'],r['cls'],r.get('flow','abc'),r['Kp']; big=int((math.sqrt(K0)+1)**2); res=None; h1=h2=Fr(0)
    if kd=='cover' and 'e1' not in r: r=dict(r,e1=1/F(r['Rb']),e2=1/F(r['Ra']))
    e1,e2=F(r['e1']),F(r['e2'])
    if kd=='rectc': h1,h2=F(r['h1']),F(r['h2']); par=[(K,2.9,al,.25) for K in (K0,big) for al in (5.,15.,45.)]
    elif kd=='nonreal': par=[(K,c,al*sg,t) for K,c,al,t in ((K0,2.9,4,.15),(K0,2.95,12,.15),(K0,3.2,30,.12),(K0,3.2,100,.12),(big,2.95,6,.15)) for sg in (1,-1)]
    else: par=((K0,2.9,4,.25),(K0,2.95,12,.25),(K0,3.2,30,.12),(K0,3.2,100,.12),(K0,3.2,10,.06),(big,2.95,6,.25))
    gs=(F(r['g1']),F(r['g2'])) if kd=='nonreal' else (F(r['g']),)
    for K,c,al,thr in par:
        Mo=model(nm,K,flow); p=int((Mo.k2<=K).sum()); k2=Mo.k2[:p]; e0=float(e1+e2)/2 if kd!='cover' else .6*float(e1)+.4*float(e2); g0=float(sum(gs))/len(gs)
        L=Mo.matrix(p)-np.diag(e0*k2+(g0 if kd!='rectc' else 0)); w=np.maximum(0.,c-2*e0*k2)
        if kd=='rectc': P=form(L-1j*np.diag(float(h1+h2)/2*k2),w,al,thr,-1 if r['n'] else 1)
        else: P=skew(L,w,al,thr) if kd=='nonreal' else form(L,w,al,thr)
        res=prove(Mo,(e1,e2),(h1,h2),gs,K,P,kd!='nonreal')
        if isinstance(res,tuple): break
    good=isinstance(res,tuple) and (kd=='nonreal' or res[0]==r['n'])
    if good or isinstance(res,tuple) or dep>=r.get('depth',4) or (e1==e2 and h1==h2): return [(good,res,K)]
    a=dict(r); b=dict(r); u,v=('h1','h2') if h2-h1>e2-e1 else ('e1','e2'); x,y=F(r[u]),F(r[v]); m=Fr(round((x+y)/2*10**9),10**9); a[v]=m; b[u]=m; return one(a,dep+1)+one(b,dep+1)
def main():
    fi,part,fo=sys.argv[1:4]; a,b=map(int,part.split('/')); rows=[json.loads(l) for l in open(fi)]; rows=[(i,r) for i,r in enumerate(rows) if r['kind']!='mono'][a::b]
    ok=bad=0; t0=time.time(); f=open(fo,'w'); say=lambda **d: print(json.dumps(d),file=f,flush=True); say(START=time.ctime(),list=os.path.basename(fi),part=part)
    for i,r in rows:
        t=time.time(); L=one(r); g=all(x[0] for x in L); ok+=g; bad+=not g; ms=[x[1][1] for x in L if isinstance(x[1],tuple)]
        say(accepted=bool(g),index=i,statement=r,parts=len(L),Kp=max(x[2] for x in L),margin=min(ms) if ms else None,found=None if g else [str(x[1][0]) if isinstance(x[1],tuple) else x[1] for x in L if not x[0]][:3],sec=round(time.time()-t,1))
    say(RESULT="p2_interval",list=os.path.basename(fi),part=part,accepted=ok,refused=bad,sec=round(time.time()-t0,1),END=time.ctime())
if __name__=="__main__": main()
