# Four blocks (II) on a ring, 12 orbitals, half filling, 853776 states, pair flux phi through the ring; t = U/8.  Double precision.
# usage: seven_four_blocks.py small    lambda = 1e-4 U, Schur complement on the products of kernel states, no expansion in lambda
#        seven_four_blocks.py large    lambda = 0.1 U, Lanczos, with and without the crystal signs (without them a flux lowers the energy)
import numpy as np, sys, scipy.sparse as sp, itertools, time
t=.125; nb=4; ns=12; a=np.array([2.,1.,1.])
def basis(n,k): return [s for s in range(1<<n) if bin(s).count('1')==k]
def hopmat(B,ix,terms,n):       # sum c_ij c+_i c_j on configurations of one spin
    r,c,v=[],[],[]
    for q,s in enumerate(B):
        for i,j,x in terms:
            if s>>j&1:
                u=s^(1<<j); g=(-1)**bin(s&((1<<j)-1)).count('1')
                if not u>>i&1: g*=(-1)**bin(u&((1<<i)-1)).count('1'); r.append(ix[u|1<<i]);c.append(q);v.append(x*g)
    return sp.csr_matrix((v,(r,c)),shape=(len(B),)*2,dtype=complex)
intra=lambda o:[(o,o+1,-t),(o+1,o,-t),(o,o+2,t),(o+2,o,t)]
# one block: kernel vectors psi[u,d]
def blockvec(k):
    B=basis(3,k); ix={s:i for i,s in enumerate(B)}; h=hopmat(B,ix,intra(0),3).toarray().real; m=len(B); H=np.kron(h,np.eye(m))+np.kron(np.eye(m),h)
    H-=np.diag([sum(((x>>i&1)-.5)*((y>>i&1)-.5) for i in range(3)) for x in B for y in B]); w,v=np.linalg.eigh(H); return w[0],{(B[i//m],B[i%m]):v[i,0] for i in range(m*m)}
E1,fm=blockvec(1);E2,fp=blockvec(2); assert abs(E1-E2)<1e-13; Eb=E1
class Sector:
    def __init__(S,m):        # m blocks in f_+
        S.k=nb+m; S.B=basis(ns,S.k); S.ix={s:i for i,s in enumerate(S.B)}; S.n=len(S.B)
        S.h0=hopmat(S.B,S.ix,sum((intra(3*b) for b in range(nb)),[]),ns)
        occ=np.array([[(s>>i&1)-.5 for i in range(ns)] for s in S.B]); S.D=-(occ@occ.T)-nb*Eb
        S.P=[]
        for c in itertools.product((0,1),repeat=nb):
            if sum(c)!=m: continue
            V=np.zeros((S.n,S.n)); f=[fp if x else fm for x in c]; nn=[2 if x else 1 for x in c]
            sg=(-1)**sum(nn[i]*nn[j] for i in range(nb) for j in range(i+1,nb))
            for ch in itertools.product(*[list(g.items()) for g in f]):
                u=d=0;x=sg
                for b,((p,q),z) in enumerate(ch): u|=p<<3*b; d|=q<<3*b; x*=z
                V[S.ix[u],S.ix[d]]+=x
            S.P.append(V)
        S.P=np.array(S.P)
    def setT(S,phi,signs):
        tm=[]
        for b in range(nb):
            y=(b+1)%nb; s=(-1. if (signs and b==nb-1) else 1.); ph=np.exp(1j*phi/2/nb)
            for i in range(3):
                for j in range(3): tm+=[(3*b+i,3*y+j,-s*ph*a[i]*a[j]),(3*y+j,3*b+i,-s*np.conj(ph)*a[i]*a[j])]
        S.T=hopmat(S.B,S.ix,tm,ns)
    def ap(S,M,V): return M@V+(M@V.T).T           # hopping of up + hopping of down
    def proj(S,V): 
        for p in S.P: V=V-p*np.vdot(p,V)
        return V
    def low(S,lam):
        TP=[S.proj(S.ap(S.T,p.astype(complex))) for p in S.P]; h=S.h0+lam*S.T
        HQ=lambda V,E:S.proj(S.ap(h,V)+S.D*V)-E*V
        n=len(S.P); PTP=np.array([[np.vdot(p,S.ap(S.T,q.astype(complex))) for q in S.P] for p in S.P]); assert abs(PTP).max()<1e-10
        X=[None]*n; E=0.
        for it in range(5):
            for k in range(n):
                x=X[k] if X[k] is not None else np.zeros_like(TP[k]); r=TP[k]-HQ(x,E) if X[k] is not None else TP[k].copy(); p=r.copy(); rr=np.vdot(r,r).real; r0=np.vdot(TP[k],TP[k]).real
                for _ in range(4000):
                    if rr<1e-20*r0: break
                    q=HQ(p,E); al=rr/np.vdot(p,q).real; x=x+al*p; r=r-al*q; r2=np.vdot(r,r).real; p=r+r2/rr*p; rr=r2
                X[k]=x
            H=-lam**2*np.array([[np.vdot(TP[i],X[j]) for j in range(n)] for i in range(n)]); e=np.linalg.eigvalsh((H+H.conj().T)/2)[0]
            if abs(e-E)<1e-10*abs(e): break
            E=e
        return e
J0,al=32.79546606,.01772204
def xxz(phi,m):
    st=[c for c in itertools.product((0,1),repeat=nb) if sum(c)==m]; ix={c:i for i,c in enumerate(st)}; H=np.zeros((len(st),)*2,complex)
    for c in st:
        for b in range(nb):
            y=(b+1)%nb; H[ix[c],ix[c]]+=al*(c[b]-.5)*(c[y]-.5)
            if c[b]==0 and c[y]==1: d=list(c);d[b],d[y]=1,0; x=-.5*np.exp(1j*phi/nb); H[ix[tuple(d)],ix[c]]+=x; H[ix[c],ix[tuple(d)]]+=np.conj(x)
    return 2*np.linalg.eigvalsh(H)[0]        # units K
M=4*(2-2*np.cos(np.pi/4)); pr=xxz(np.pi,2)-xxz(0.,2); S=Sector(2); t0=time.time()
if sys.argv[1]=='small':
    lam=1e-4; K=lam**2*J0/2; e=[]
    for phi in (0.,np.pi): S.setT(phi,1); e.append(S.low(lam))
    print('lambda = %.0e: E(0) = %.8e U, E(pi)-E(0) = %.6e U = %.6f K = %.4f K M; pair magnet of second order %.6f K'%(lam,e[0],e[1]-e[0],(e[1]-e[0])/K,(e[1]-e[0])/K/M,pr))
else:
    import scipy.sparse.linalg as sla
    n=S.n; v0=sum(p for p in S.P).astype(complex).ravel(); lam=.1; K=lam**2*J0/2; e={}
    for sg in (1,0):
        for phi in (0.,np.pi):
            S.setT(phi,sg); h=(S.h0+lam*S.T).tocsr(); op=sla.LinearOperator((n*n,)*2,matvec=lambda v:(S.ap(h,v.reshape(n,n))+S.D*v.reshape(n,n)).ravel(),dtype=complex)
            e[sg,phi]=sla.eigsh(op,k=1,which='SA',v0=v0+.01*np.random.default_rng(0).normal(size=n*n),ncv=12,tol=1e-9)[0][0]
    print('lambda = %.1f: with the signs E(pi)-E(0) = %.5e = %.4f K = %.4f K M'%(lam,e[1,np.pi]-e[1,0.],(e[1,np.pi]-e[1,0.])/K,(e[1,np.pi]-e[1,0.])/K/M)); print('   without the signs E(pi)-E(0) = %.5e; E(0) without minus E(0) with signs = %.5e'%(e[0,np.pi]-e[0,0.],e[0,0.]-e[1,0.]))
import resource; print('RESULT seven_four_blocks done, %.0f s, memory %.0f MB'%(time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)))
