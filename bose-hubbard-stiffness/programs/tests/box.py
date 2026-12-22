# Exact ground states on small tori (library 1) and the stiffness from second order perturbation theory.
import os, sys
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ.setdefault(k,'1')
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import itertools, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
np.set_printoptions(linewidth=150); rng=np.random.default_rng(7)
def basis(V,N):
    c=np.array(list(itertools.combinations(range(V+N-1),N)),dtype=np.int64).reshape(-1,N)-np.arange(N)
    S=np.zeros((len(c),V),dtype=np.int16); np.add.at(S,(np.repeat(np.arange(len(c)),N),c.ravel()),1); return S
class Box:
    def __init__(s,dims,N):
        s.dims=dims; s.V=V=int(np.prod(dims)); s.N=N; s.S=S=basis(V,N); s.D=len(S)
        s.key=rng.integers(1,2**61,V,dtype=np.int64); h=S.astype(np.int64)@s.key; s.o=np.argsort(h); s.h=h[s.o]; assert (s.h[1:]>s.h[:-1]).all()
        s.xs=np.array(list(np.ndindex(*dims))); s.id={tuple(x):i for i,x in enumerate(s.xs)}
        s.H0=S.astype(np.int64)@s.key; s.T={}
    def sh(s,i,r): return s.id[tuple((s.xs[i]+r)%s.dims)]
    def hop(s,x,y):             # a_x^* a_y
        if (x,y) in s.T: return s.T[x,y]
        S=s.S; j=np.nonzero(S[:,y]>0)[0]
        if x==y: M=sp.csr_matrix((S[:,x].astype(float),(range(s.D),range(s.D))),(s.D,s.D))
        else:
            v=np.sqrt(S[j,y]*(S[j,x]+1.0)); i=s.o[np.searchsorted(s.h,s.H0[j]+s.key[x]-s.key[y])]; M=sp.csr_matrix((v,(i,j)),(s.D,s.D))
        s.T[x,y]=M; return M
    def bonds(s):
        E=np.eye(len(s.dims),dtype=int); return [(s.sh(x,E[j]),x,j) for x in range(s.V) for j in range(len(s.dims))]   # hop x -> x+e_j
def solve(H,E,b,p):
    P=lambda v:v-p*(p@v); n=len(b); b=P(b); nb=np.linalg.norm(b)
    if nb<1e-13: return 0*b
    x,info=sl.minres(sl.LinearOperator((n,n),matvec=lambda v:P(H@P(v)-E*P(v))),b/nb,rtol=1e-11,maxiter=6000); assert info==0; return P(x)*nb
def ground(H):
    w,v=sl.eigsh(H,k=1,which='SA',tol=1e-12,v0=np.ones(H.shape[0])); p=v[:,0]; return w[0],p*np.sign(p.sum())
def run(dims,N,Us,B=None):
    B=B or Box(dims,N); V=B.V; d=len(dims); L=dims[0]; rho=N/V; bd=B.bonds()
    Kin=-sum(B.hop(x,y)+B.hop(y,x) for x,y,j in bd); I=(B.S.astype(float)*(B.S-1)).sum(1)/2
    out=[]
    for U in Us:
        H=(Kin+sp.diags(U*I)).tocsr(); E,p=ground(H)
        G=np.array([p@(B.hop(0,r)@p) for r in range(V)]); q=2*np.pi*B.xs/np.array(dims)
        a=np.array([(G*np.cos(B.xs@k)).sum() for k in q]); n0=a[0]/V; kap=(a[1:]**2).sum()/V
        S=G.copy(); S[0]+=.5; Z=S.reshape(L,-1); m=(Z.min(0)**2).mean(); tau=(kap*L/V)**.5
        T0=8*rho*(n0**2+(kap+rho)/V); lb1=4*m*m/T0; lb2=max(0,n0-tau)**4/(2*rho*(n0**2+(kap+rho)/V))
        res={}
        for name,prof in B.prof.items():
            A=np.array([prof(B.xs[y]) if j==0 else 0. for x,y,j in bd])
            Jp=sum(A[i]*(B.hop(x,y)-B.hop(y,x)) for i,(x,y,j) in enumerate(bd) if A[i]!=0)@p
            z=solve(H,E,Jp,p); g1=G[B.sh(0,np.eye(d,dtype=int)[0])]
            res[name]=(2*g1*(A**2).sum()-2*Jp@z)/(2*(A**2).sum())
        out.append((U,n0,kap,g1,lb1,lb2,res)); tr=[v for k,v in res.items() if k[0]!='L']
        print('%s N=%d U=%g n0=%.4f kap=%.4f G=%.4f | bound (1.5) %.5f bound (1.6) %.5f | n_s min %.5f max %.5f long %s | ratio %.3f'%(dims,N,U,n0,kap,g1,lb1,lb2,min(tr),max(tr),['%.1e'%v for k,v in res.items() if k[0]=='L'],lb1/min(tr)),flush=True)
    return out
def profiles(B):
    q=2*np.pi/np.array(B.dims); P={'T0':lambda x:1.}
    if len(B.dims)>1:
        P['Tc']=lambda x:np.cos(q[1]*x[1]); P['Ts']=lambda x:np.sin(q[1]*x[1]); f=rng.normal(size=B.dims[1:]); P['Trand']=lambda x:f[tuple(x[1:])]
        if len(B.dims)>2: P['Tcc']=lambda x:np.cos(q[1]*x[1]+q[2]*x[2])
    P['Lgrad']=lambda x:np.sin(q[0]*(x[0]+1))-np.sin(q[0]*x[0]); B.prof=P; return B
def finish(name,ok,text,control=None):
    # normal run: RESULT line, exit status 0 if ok.  control run: the wrong statement must fail; then REFUSED, exit status 1.
    if control is not None:
        print(('REFUSED ' if control else 'CONTROL ACCEPTED ')+text); sys.exit(1 if control else 0)
    print('RESULT',name,text if ok else 'FAILED '+text); sys.exit(0 if ok else 1)
