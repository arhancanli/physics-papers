"""Floating point: spectrum of the linearisation at the stored flow in one class, matrix-free (products on a physical grid, exact Galerkin), in the FULL index set of the stored flow (20,22,47): 30,476 unknowns per class.
Shift-invert at z0, GMRES preconditioned with a dense LU on low indices (matrix elements of op2.py, single precision: also a test of the two ways to compute them against each other) and the Stokes part on the rest. usage: spec.py CLASS Z0 [LAMLOW]"""
from base import *
import scipy.sparse.linalg as sp,scipy.fft as sf
c_,z0=sys.argv[1],float(sys.argv[2]);Lam=float(sys.argv[3]) if len(sys.argv)>3 else 400.;si,ss=CLS[c_];XZc=setclass(c_);L,N,J=20,22,47
inset=lambda l,n,j:(l/(L+.5))**3+(n/(N+.5))**3+(j/(J+.5))**3<=1
Q=(3*(J+2))//2+2;yn,w=gauss(Q);F=prof(J,yn);y=np.array([float(t.mid()) for t in yn]);nx,nz=64,72
class Cl:
    def __init__(S,XZ,ss):
        S.mask=np.zeros((2,L+1,N+1,J+1),bool);S.fac=np.zeros((2,2,L+1,N+1,2,3),complex)     # ty, parity of j, l, n, sign of l, component
        for ty in (0,1):
            for l in range(L+1):
                for n in range(N+1):
                    for j in range(2-ty,J+1):
                        t=XZ(ty,l,n,j)
                        if t is not None and inset(l,n,j):
                            S.mask[ty,l,n,j]=1
                            for i,s in enumerate((1,-1) if l else (1,)):
                                h=core.hat(ty,l,n,t,s,1) if l+n else ([(1.,0),None,None] if ss>0 else [None,None,(1.,0)])
                                for a in range(3): S.fac[ty,j%2,l,n,i,a]=h[a][0] if h[a] else 0.
def synth(S,x):
    V=np.zeros((nx,nz//2+1,3,Q),complex);D=np.zeros_like(V);lp=np.arange(L+1);lm=(-lp)%nx
    for ty in (0,1):
        for p in (0,1):
            P=[x[ty][:,:,p::2]@F[3*ty+c][p::2] for c in range(3-ty)]
            for i,ix in enumerate((lp,lm)):
                for a in range(3):
                    f=S.fac[ty,p,:,:,i,a][:,:,None]
                    if f.any(): e=1 if (ty==0 and a!=1) else 0;V[ix,:N+1,a]+=f*P[e];D[ix,:N+1,a]+=f*P[e+1]
    kx=1j*al*np.r_[np.arange(nx//2),np.arange(-nx//2,0)][:,None,None,None];kz=1j*ga*np.arange(nz//2+1)[None,:,None,None];ph=lambda h:sf.irfft(sf.ifft(h,axis=0),nz,axis=1)*nx*nz
    return ph(V),[ph(kx*V),ph(D),ph(kz*V)]
def proj(S,f):
    h=sf.fft(sf.rfft(f,axis=1),axis=0)/nx/nz;g=np.zeros((2,L+1,N+1,J+1));lp=np.arange(L+1);lm=(-lp)%nx;wt=(1+(np.arange(N+1)>0))[None,:,None]
    for ty in (0,1):
        for p in (0,1):
            for a in range(3):
                e=1 if (ty==0 and a!=1) else 0;r=0.
                for i,ix in enumerate((lp,lm)): r=r+(S.fac[ty,p,:,:,i,a][:,:,None].conj()*h[ix,:N+1,a]).real
                g[ty][:,:,p::2]+=wt*((r*w)@F[3*ty+e][p::2].T)
    return g*S.mask
B=Cl(makeXZ(1,1),1);C=Cl(XZc,ss);xs=np.zeros((2,L+1,N+1,J+1))
for k,v in SOL.items(): assert B.mask[k];xs[k]=v
assert B.mask.sum()==len(SOL);U,DU=synth(B,xs);U=U.copy();U[:,:,0]+=y;DU[1]=DU[1].copy();DU[1][:,:,0]+=1
l=np.arange(L+1)[:,None,None];n=np.arange(N+1)[None,:,None];k2=(al*l)**2+(ga*n)**2;mu=(1.+(l>0))*(1+(n>0));k2i=np.where(k2>0,k2,1.);PP=[(F[c]*w)@F[c].T for c in range(4)]
def gram(S,x): return np.stack([(x[0]/k2i+2*(x[0]@PP[1])+k2*(x[0]@PP[0]))/mu,(x[1]+k2*(x[1]@PP[3]))/mu])*S.mask
def mass(S,x): return np.stack([((x[0]@PP[1])/k2i+x[0]@PP[0])/mu,(x[1]@PP[3])/mu])*S.mask
def conv(S,x):
    v,D=synth(S,x);f=np.zeros((nx,nz,3,Q))
    for d in range(3): f+=U[:,:,d,None]*D[d]+v[:,:,d,None]*DU[d]
    return RE*proj(S,f)
r=gram(B,xs);v,D=synth(B,xs);f=np.zeros((nx,nz,3,Q))
for d in range(3): f+=U[:,:,d,None]*DU[d]
r=r+RE*proj(B,f);note('flow: |u_h| %.9f, largest Galerkin defect coefficient %.1e'%(math.sqrt((xs*gram(B,xs)).sum()),abs(r).max()));del v,D,f
In={}
for l_ in range(L+1):
    for n_ in range(N+1):
        for ty in (0,1):
            for p in (0,1):
                js=[j for j in range(2-ty,40) if j%2==p and XZc(ty,l_,n_,j) is not None and inset(l_,n_,j) and op2.low(ty,j,(al*l_)**2+(ga*n_)**2)<Lam]
                if js: In[(ty,l_,n_,p)]=js
S=op2.Sys(dict(cut=None,Lam=Lam,kappa=.01,s=[.7054,.05,6.4988,-11.1464,5.2559],smax=1.37,bare=1,In=In),pad=0,W=SOL);nl=S.n;A=np.zeros((nl,nl),np.float32,order='F')
for q,(a,X) in S.U.items():
    A[:,S.ix[q]]=S.rows(*q,a,X,False)[0]
A[np.arange(nl),np.arange(nl)]+=1
def tolow(g):
    o=np.zeros(nl)
    for q,(a,X) in S.U.items(): o[S.ix[q]]=X@g[q[0],q[1],q[2],a]
    return o
def fromlow(v):
    g=np.zeros((2,L+1,N+1,J+1))
    for q,(a,X) in S.U.items(): g[q[0],q[1],q[2],a]=X.T@v[S.ix[q]]
    return g
v=np.random.default_rng(1).standard_normal(nl);x=fromlow(v);d=tolow(gram(C,x)+conv(C,x))-A@v;note('class',c_,'low block',nl,': matrix-free against the matrix elements of op2.py, relative difference %.1e'%(np.linalg.norm(d)/np.linalg.norm(A@v)))
for q,(a,X) in S.U.items(): A[S.ix[q],S.ix[q]]-=z0*(X@l2(S,q[0],a,q[1],q[2])@X.T)
lu=sl.lu_factor(A,overwrite_a=True,check_finite=False);S.W=S.grp=None;lowm=np.zeros_like(C.mask)
for q,(a,X) in S.U.items(): lowm[q[0],q[1],q[2],a]=1
hi=C.mask&~lowm;inv=[]
for ty in (0,1):
    M=np.zeros((L+1,N+1,J+1,J+1));I=np.eye(J+1)
    for a in range(L+1):
        for b in range(N+1):
            K=float((al*a)**2+(ga*b)**2);m=(1+(a>0))*(1+(b>0));G=(I/(K or 1.)+2*PP[1]+K*PP[0]-z0*(PP[1]/(K or 1.)+PP[0])) if ty==0 else I+K*PP[3]-z0*PP[3];h=hi[ty,a,b];G=np.where(h[:,None]&h[None],G/m,I);M[a,b]=np.linalg.inv(G)
    inv.append(M)
sh=xs.shape;ct=[0,0]
def pre(b): g=b.reshape(sh)*C.mask;o=np.stack([np.einsum('abij,abj->abi',inv[t],g[t]*hi[t]) for t in (0,1)])*hi;return (o+fromlow(sl.lu_solve(lu,tolow(g).astype(np.float32),check_finite=False).astype(float))).ravel()
def op(b): ct[0]+=1;x=b.reshape(sh)*C.mask;return (gram(C,x)+conv(C,x)-z0*mass(C,x)).ravel()+b*(~C.mask).ravel()
nn=xs.size;OPm=sp.LinearOperator((nn,nn),matvec=op,dtype=float);PRm=sp.LinearOperator((nn,nn),matvec=pre,dtype=float)
def solve(b):
    ct[1]+=1;x,info=sp.gmres(OPm,mass(C,b.reshape(sh)*C.mask).ravel(),rtol=float(os.environ.get('XR','1e-8')),atol=0.,restart=60,maxiter=5,M=PRm);assert info==0;chk();return x
rng=np.random.default_rng(2);wv,vec=sp.eigs(sp.LinearOperator((nn,nn),matvec=solve,dtype=float),k=5 if c_ in('SSS','AAS') else 4,ncv=18,tol=float(os.environ.get('XT','1e-7')),v0=rng.standard_normal(nn)*C.mask.ravel())
z=z0+1/wv;o=np.argsort(z.real)
for i in o:
    v=vec[:,i].reshape(sh);R=sum((gram(C,t)+conv(C,t)-z[i].real*mass(C,t))*s for t,s in ((v.real,1.),(v.imag,1j)))-1j*z[i].imag*(mass(C,v.real)+1j*mass(C,v.imag));pr('  z %.6f%+.6fi growth %.7f%+.6fi residual %.1e'%(z[i].real,z[i].imag,-z[i].real/RE,-z[i].imag/RE,abs(R).max()))
note('RESULT spectrum class %s (s1,s1s3,s3) unknowns %d, applications %d, solves %d; growth rates: '%(c_,C.mask.sum(),*ct)+' '.join('%.6f'%(-z[i].real/RE)+('' if abs(z[i].imag)<1e-6 else '%+.5fi'%(-z[i].imag/RE)) for i in o))
