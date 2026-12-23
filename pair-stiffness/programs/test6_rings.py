"""Test 6: rings of attractive sites, k=(n_up-n_dn)^2 (gap 1 of the odd states, W=4 lambda), hopping lambda, half filling: Propositions 10.4 and 10.5 in one dimension.
Written separately from the programs of group 5.  Matrix-free diagonalisation, H acts on matrices psi(up,down).
Checks: period h/2e at a generic flux, pair binding 2E(L+1)-E(L)-E(L+2) >= 2 sqrt(1-8 lambda) at three fluxes, barrier.  Controls: free electrons, blocks with an odd lowest level."""
import numpy as np, itertools, sys, resource, scipy.sparse as sp
from scipy.sparse.linalg import eigsh, LinearOperator
def words(n,m): return np.sort(np.array([sum(1<<i for i in c) for c in itertools.combinations(range(n),m)],dtype=np.int64))
def ones(x):
    x=x.copy(); c=np.zeros_like(x)
    while x.any(): c+=x&1; x>>=1
    return c
def kinetic(st,L,lam,phase):
    r=[];c=[];v=[]
    for i in range(L):
        j=(i+1)%L; amp=(-1)**(L//2-1)*np.exp(1j*phase) if i==L-1 else 1.
        for p,q,a in ((i,j,amp),(j,i,np.conj(amp))):
            m=((st>>q)&1==1)&((st>>p)&1==0); s=st[m]; lo,hi=min(p,q),max(p,q)
            sg=1-2*(ones(s&(((1<<hi)-1)^((1<<(lo+1))-1)))&1); r.append(np.searchsorted(st,s^(1<<q)^(1<<p))); c.append(np.nonzero(m)[0]); v.append(-lam*a*sg)
    return sp.csr_matrix((np.concatenate(v),(np.concatenate(r),np.concatenate(c))),shape=(len(st),)*2,dtype=complex)
def energy(L,N,lam,phi,kind):                   # lowest energy with N electrons; every multiplet has a member with S^z=0 or 1/2
    a,b=(N+1)//2,N//2; A,B=words(L,a),words(L,b); KA,KB=kinetic(A,L,lam,phi/2),kinetic(B,L,lam,phi/2)
    s=ones((A[:,None]^B[None,:]).ravel()).reshape(len(A),len(B)).astype(float); D={'attractive':s,'free':0*s,'odd':L-s}[kind]; n=D.size
    f=lambda x:(lambda X:(KA@X+(KB@X.T).T+D*X).ravel())(x.reshape(D.shape))
    if n<600: return np.linalg.eigvalsh(np.array([f(e) for e in np.eye(n,dtype=complex)]).T)[0]
    v0=np.where(D.ravel()==D.min(),1.,.01)*(1+.1*np.random.default_rng(3).random(n))+0j
    return eigsh(LinearOperator((n,n),matvec=f,dtype=complex),k=1,which='SA',ncv=min(24,n-1),tol=1e-12,v0=v0)[0][0]
ok=True; pi=np.pi; lam=.1
print("units J=lambda^2, lambda=%.2f; d(L)=|E(phi+2pi)-E(phi)|/J at half filling"%lam)
tab={}
for kind in ('attractive','free'):
    for phi in (0,pi/2):
        d=[abs(energy(L,L,lam,phi+2*pi,kind)-energy(L,L,lam,phi,kind))/lam**2 for L in (4,6,8,10)]; tab[kind,phi]=d
        print("  %-10s phi=%.4f  L=4,6,8,10: %s"%(kind,phi,"  ".join("%.3e"%x for x in d)))
ok&=all(b<.05*a for phi in (0,pi/2) for a,b in zip(tab['attractive',phi],tab['attractive',phi][1:])); ok&=all(tab['free',phi][3]>.2*tab['free',phi][0] for phi in (0,pi/2))
print("barrier L*[E(pi)-E(0)]/J, L=4,6,8,10: "+"  ".join("%.3f"%(L*(energy(L,L,lam,pi,'attractive')-energy(L,L,lam,0,'attractive'))/lam**2) for L in (4,6,8,10)))
for kind in ('attractive','odd'):
    for lm in (.05,.1):
        g=[2*energy(L,L+1,lm,phi,kind)-energy(L,L,lm,phi,kind)-energy(L,L+2,lm,phi,kind) for L in (4,6,8) for phi in (0,pi/2,pi)]; m=2*np.sqrt(1-8*lm)
        print("  %-10s lambda=%.2f  pair binding, smallest of L=4,6,8 and phi=0,pi/2,pi: %.4f   bound %.4f"%(kind,lm,min(g),m)); ok&=(min(g)>=m) if kind=='attractive' else (max(g)<m)
ok&=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss<6e8*(1 if sys.platform=='darwin' else 1/1024)
print("RESULT ok" if ok else "RESULT FAILED"); sys.exit(0 if ok else 1)
