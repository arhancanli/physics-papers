# Library 2, written separately from box.py: exact ground states on small tori.  Run as a program it computes n_s twice, by fourth order
# differences of the ground energy in the twist and by perturbation theory, and compares with Theorem 1.1; for N<=5 also Lemma 5.1 and
# G_j >= -DE/(4V) at finite twist.  control: a longitudinal profile.
import os, sys
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ.setdefault(k,'1')
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import itertools, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
rng=np.random.default_rng(4)
def basis(M,N):
    # all occupation vectors of M modes with N particles (bars)
    c=np.fromiter(itertools.chain.from_iterable(itertools.combinations(range(M+N-1),M-1)),dtype=np.int64).reshape(-1,M-1)
    n=np.diff(np.concatenate([-np.ones((len(c),1),int),c,np.full((len(c),1),M+N-1)],1),axis=1)-1
    p=(N+1)**np.arange(M,dtype=np.int64); k=n@p; o=np.argsort(k); return n[o],k[o],p
class Sys:
    def __init__(s,M,N): s.M,s.N=M,N; s.n,s.k,s.p=basis(M,N); s.D=len(s.k)
    def hop(s,x,y):      # a_x^* a_y as (row,col,val)
        j=np.nonzero(s.n[:,y]>0)[0]
        if x==y: return j,j,s.n[j,y].astype(float)
        i=np.searchsorted(s.k,s.k[j]-s.p[y]+s.p[x]); return i,j,np.sqrt(s.n[j,y]*(s.n[j,x]+1.0))
    def mat(s,r,c,v): return sp.csr_matrix((v,(r,c)),shape=(s.D,s.D))
def lattice(L,d):
    S=np.array(list(itertools.product(range(L),repeat=d))); ix={tuple(a):i for i,a in enumerate(S)}
    nb=[[ix[tuple((a+np.eye(d,dtype=int)[j])%L)] for a in S] for j in range(d)]; return S,ix,nb
def start(H): return np.random.default_rng(1).standard_normal(H.shape[0]).astype(H.dtype)      # fixed, so that every run gives the same digits
def low(H,v0=None):
    if v0 is None: v0=start(H)
    w,v=sl.eigsh(H,k=1,which='SA',tol=1e-13,ncv=40,v0=v0,maxiter=20000); return w[0],v[:,0]
def d2(E,h): return (-E(2*h)+16*E(h)-30*E(0)+16*E(-h)-E(-2*h))/(12*h*h)
def one(L,d,N,Us,profiles):
    S,ix,nb=lattice(L,d); V=L**d; s=Sys(V,N); rho=N/V
    hops=[[s.hop(nb[j][x],x) for x in range(V)] for j in range(d)]
    K0=sum((s.mat(*hops[j][x]) for j in range(1,d) for x in range(V)),start=sp.csr_matrix((s.D,s.D))); K0=K0+K0.T
    r=np.concatenate([h[0] for h in hops[0]]); c=np.concatenate([h[1] for h in hops[0]]); v=np.concatenate([h[2] for h in hops[0]])
    lab=np.concatenate([np.full(len(h[0]),x) for x,h in enumerate(hops[0])])
    mom=2*np.pi*S/L; bad=lon=cnt=0; rmax=0
    for U in Us:
        diag=sp.diags(0.5*U*(s.n*(s.n-1)).sum(1).astype(float))
        def H(a): T=s.mat(r,c,v*np.exp(1j*a[lab])); return (diag-K0-T-T.getH()).tocsr()
        R1=s.mat(r,c,v); H0=(diag-K0-R1-R1.T).tocsr(); E0,psi=low(H0); psi=np.abs(psi); psi/=np.linalg.norm(psi)
        G=np.zeros((V,V))
        for x in range(V):
            for y in range(V):
                i,j,w=s.hop(x,y); G[x,y]=(psi[i]*w*psi[j]).sum()
        F=np.exp(-1j*mom@S.T)/np.sqrt(V); ap=np.real(np.einsum('px,xy,py->p',F.conj(),G,F)); n0=ap[0]/V; kap=(ap[1:]**2).sum()/V
        tau=np.sqrt(kap/L**(d-1)); den=2*rho*(n0**2+(kap+rho)/V); bA=max(0,n0-tau)**4/den
        SS=G+0.5*np.eye(V); z=[tuple(a[1:]) for a in S]; sg={}
        for u in range(V): sg[z[u]]=min(sg.get(z[u],9e9),SS[u,0])
        m=np.mean([q**2 for q in sg.values()]); bM=m*m/den
        out=[]
        for name,a in profiles(S,L):
            A=s.mat(r,c,v*a[lab]); j=(A-A.T)@psi; W=(a**2).sum(); dia=psi@(s.mat(r,c,v*a[lab]**2)@psi)*2
            if np.linalg.norm(j)<1e-11: x=np.zeros_like(j)
            else:
                P=lambda f: f-psi*(psi@f)
                op=sl.LinearOperator(H0.shape,matvec=lambda f:P(H0@P(f)-E0*P(f)),dtype=float); x,info=sl.minres(op,P(j),rtol=1e-12,maxiter=4000)
            nP=(dia-2*(j@x))/(2*W); ee={}
            def E(e):
                if e not in ee: ee[e]=low(H(e*a),psi.astype(complex))[0]
                return ee[e]
            nD=d2(E,0.04)/(2*W); out.append((name,nP,nD))
            if name=='long': cnt+=1; lon+=abs(nP)<1e-5 and bM>1e-3
            if name!='long': bad+=(nP<bM-1e-9) or bM<bA-1e-12 or abs(nP-nD)>2e-5; rmax=max(rmax,bM/nP)
        print('%d^%d N=%d U=%-5g n0 %.5f Gamma %.5f tau %.4f G %.5f | bound (1.6) %.6f  bound (1.5) %.6f | '%(L,d,N,U,n0,kap,tau,G[nb[0][0],0],bA,bM)+' '.join('%s %.6f/%.6f'%o for o in out),flush=True)
        # finite twist
        if N<=5:
            for th in (0.4,1.5,3.0):
                t=th/L; Et,f=low(H(np.full(V,t)),psi.astype(complex)); g=np.zeros((V,V),complex)
                Ht=H(np.full(V,t)); w2=sl.eigsh(Ht,k=2,which='SA',v0=start(Ht),return_eigenvectors=False)
                if abs(w2[0]-w2[1])<1e-7: continue
                for x in range(V):
                    for y in range(V): i,j,w=s.hop(x,y); g[x,y]=(f[i].conj()*w*f[j]).sum()
                b=np.real(np.einsum('px,xy,py->p',F.conj(),g,F)); b2=np.real(np.einsum('px,xy,py->p',F,g,F.conj()))
                DE=Et-E0; best=0
                p1=mom[:,0]                       # a_p=<a_p^*a_p>, a_p=V^-1/2 sum e^{-ipx}a_x : phase e^{ip(x-y)} on <a_x^*a_y>
                cc=4/V*abs((b2*(b2+1)*np.sin(p1-t)).sum()); m2=2/V**2*(b2*(b2+1)).sum(); lb=cc**2/(16*N*m2)*(1-rho*cc/(6*N*m2))
                Gj=[np.real(np.exp(1j*t*(jj==0))*g[nb[jj][0],0]) for jj in range(d)]
                ok=DE>=lb-1e-9 and min(Gj)>=-DE/(4*V)-1e-12; bad+=not ok
                print('    theta %.1f DE %.6f  bound of Lemma 5.1 %.6f  min G_j %.4f %s'%(th,DE,lb,min(Gj),'' if ok else 'VIOLATED'),flush=True)
    print('  dim',s.D,'violations',bad,'max bound/n_s %.4f'%rmax,flush=True); return bad,lon,cnt
def prof(S,L):
    R=rng.normal(size=L); f=rng.normal(size=(L,)*(S.shape[1]-1))
    return [('unif',np.ones(len(S))),('cos',np.cos(2*np.pi*S[:,1]/L)),('rand',np.array([f[tuple(a[1:])] for a in S])),('long',np.cos(2*np.pi*S[:,0]/L))]
if __name__=='__main__':
    if 'control' in sys.argv[1:]:
        b,l,c=one(3,3,2,(1,9,60),prof); print('REFUSED' if l==c else 'CONTROL ACCEPTED','a longitudinal profile has n_s=0 and violates the bound in %d of %d cases'%(l,c)); sys.exit(1 if l==c else 0)
    r=[one(3,3,2,(1,9,60),prof),one(3,3,3,(2,9),prof),one(3,2,4,(1,8),prof),one(3,2,9,(1,3.35,20),prof)]; b=sum(x[0] for x in r)
    print('RESULT stiffness_differences',('' if b==0 else 'FAILED ')+'%d ground states, violations %d'%(sum(x[2] for x in r),b)); sys.exit(1 if b else 0)
