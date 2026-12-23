# The statements of the paper on small systems, in floating point.  Illustration only, no part of any proof.
# Fermion Hamiltonians are built from creation and annihilation matrices on Fock space, without Jordan-Wigner or duality formulas of the paper.
import itertools, json, os, sys, time
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
rng=np.random.default_rng(20261223); t0=time.time(); good=True
def say(ok,txt):
    global good; good&=bool(ok); print(('ok    ' if ok else 'WRONG ')+txt+'  (%.0f s)'%(time.time()-t0),flush=True)
ROWS=[[float(x) for x in r[:5]] for r in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'rows.json')))]
# 1. the correlation inequality for couplings of any sign
def mean(J,f,o):
    n=len(f); s=1.-2*((np.arange(1<<n)[:,None]>>np.arange(n))&1); e=np.einsum('xi,ij,xj->x',s,np.triu(J,1),s)+s@f; w=np.exp(e-e.max()); return (w@s[:,o])/w.sum()
big=0; bad=0; cov=0
for k in range(12000):
    n=int(rng.integers(2,7)); a=rng.choice([.3,1.,3.]); J=np.triu(a*rng.normal(size=(n,n)),1); J=J+J.T
    if k%3==0: J*=rng.random((n,n))<.6; J=np.triu(J,1); J=J+J.T
    g=rng.choice([.3,1.,4.])*rng.normal(size=n); h=rng.choice([.3,1.,4.])*rng.normal(size=n)*(rng.random(n)<.7); o=int(rng.integers(n))
    l=abs(mean(J,g+h,o)-mean(J,g-h,o)); r=2*mean(abs(J),abs(h),o); big=max(big,l-r*(1+1e-10)-1e-11); bad+=l>2*abs(mean(J,abs(h),o))+1e-9
    d=1e-4*np.eye(n)[(o+1)%n]; c=abs(mean(J,g+d,o)-mean(J,g-d,o))/2e-4; cov=max(cov,c-mean(abs(J),1e6*np.eye(n)[(o+1)%n],o)-1e-6)
say(big<=0,'inequality, 12000 random cases: largest left side minus right side is not positive'); say(cov<=0,'covariance bound: no violation'); say(bad>0,'control, |J| replaced by J on the right side: %d violations'%bad)
# 2. fermions on Fock space
def ladder(M):
    n=1<<M; x=np.arange(n); C=[]
    for i in range(M):
        y=x[(x>>i)&1==1]; sg=1.-2*(np.array([bin(v&((1<<i)-1)).count('1') for v in y])&1); C.append(sp.csr_matrix((sg,(y^(1<<i),y)),(n,n)))
    return C,np.array([bin(v).count('1')&1 for v in x])
MEM={}
def fermi(M,t,mu,U,bc=0):                             # bc = 0 open, +1 periodic, -1 antiperiodic; t = Delta on every bond
    if M not in MEM: MEM[M]=ladder(M)
    C,odd=MEM[M]; N=[(c.T@c).diagonal()-.5 for c in C]; H=sp.diags(sum(-mu[i]*N[i] for i in range(M))+sum(U[i]*N[i]*N[(i+1)%M] for i in range(M if bc else M-1))).tocsr()
    for i in range(M if bc else M-1):
        a,b=C[i],C[(i+1)%M]*(1 if i<M-1 else bc); h=-t[i]*(a.T@b)+t[i]*(a@b); H=H+h+h.T
    return H,odd
def low(H,sel,k=2,vec=False):
    i=np.flatnonzero(sel); w,v=sla.eigsh(H[i][:,i],k=k,which='SA',tol=1e-11); j=np.argsort(w)
    if not vec: return w[j]
    y=np.zeros(H.shape[0]); y[i]=v[:,j[0]]; return w[j],y
s1=s2=9; L=9
for lam,g,m,phi,th in ROWS:
    for sg in itertools.product((1,-1),repeat=2):
        for dis in (0,1):
            t=1+dis*rng.exponential(.3,L); mu=2*g*sg[0]*(np.ones(L) if not dis else rng.uniform(-1,1,L)); U=4*lam*sg[1]*(np.ones(L) if not dis else rng.uniform(-1,1,L)); H,odd=fermi(L,t,mu,U)
            e=low(H,odd==0); o=low(H,odd==1); s1=min(s1,e[1]-e[0]-m,o[1]-o[0]-m); s2=min(s2,2*(g+lam*np.exp(th))*np.exp(-th*(L-9))-abs(e[0]-o[0]))
say(s1>0 and s2>0,'open chain of %d sites, all rows, both signs of mu and U, with and without disorder: smallest (gap - m) %.3f, smallest (bound - splitting) %.3f'%(L,s1,s2))
# 3. the edge operator, homogeneous chain of 11 sites: F is read off from the two ground vectors
L=11; n=1<<L; x=np.arange(n); txt=[]; okg=True; nc=[]; bk=[]
for lam,g,m,phi,th in [r for r in ROWS if (r[0],r[1]) in ((.25,.24),(.25,.485),(.5,.19),(.5,.095),(.1,.705))]:
    for sU in (1,-1):
        H,odd=fermi(L,np.ones(L),2*g*np.ones(L),4*lam*sU*np.ones(L)); C,_=MEM[L]; E0,p0=low(H,odd==0,1,True); E1,p1=low(H,odd==1,1,True); X=(C[0]+C[0].T).tocsr(); er=[]
        XP=X@p0; XP*=np.sign(XP[np.argmax(abs(XP))]*p1[np.argmax(abs(XP))])
        for ell in (2,5,8):                                                  # Gamma = f(n_1..n_ell) X; f = p1/(X p0) at the configuration with tau'_j = + for j > ell
            z=2*((x[:,None]>>np.arange(L))&1)-1; tp=np.cumprod(z[:,::-1],1)[:,::-1]; tp=np.hstack([tp[:,1:],np.ones((n,1),int)]); tq=tp.copy(); tq[:,ell:]=1    # tau'_1..tau'_L
            z1=np.prod(z,1)[:,None]*tq[:,:1]; zq=np.hstack([z1,tq[:,1:]*tq[:,:-1]]); y=(((zq+1)//2)*(1<<np.arange(L))).sum(1); s=odd==1
            f=np.zeros(n); f[s]=p1[y[s]]/XP[y[s]]; e=np.linalg.norm(f*XP-p1); eta=2*(1+np.sqrt(1+4*(g+lam)**2))*np.exp(-th*(ell-7))/(1-np.exp(-th)); er.append(e); okg&=e<=np.expm1(min(eta,50)); okg&=np.ptp([f[(x&((1<<ell)-1))==q][odd[(x&((1<<ell)-1))==q]==1] for q in range(1<<ell)],axis=1).max()<1e-9
            if ell==5:                                                       # norm of [H, Gamma], and the way back
                q=x&((1<<ell)-1); a=np.zeros(1<<ell); a[q[s]]=f[s]; G=(sp.diags(a[q])@X).tocsr(); K=(H@G-G@H).tocsr(); back=G@p1; j=np.argmax(abs(back)); back*=np.sign(back[j]*p0[j])
                nc.append(sla.svds(K,k=1,return_singular_vectors=False,tol=1e-6)[0]); bk.append(np.linalg.norm(back-p0))
        txt.append('|mu|/2t=%.3f U/t=%+.0f: %s'%(g,4*lam*sU,' '.join('%.1e'%e for e in er)))
say(okg,'edge operator on the first 2, 5, 8 of 11 sites depends only on these sites; error ||Gamma psi_even - psi_odd||: '+'; '.join(txt))
say(True,'the same operator on the first 5 sites, numerical values only: norm of its commutator with H from %.1f to %.1f (units t), error on the way back from %.1e to %.1e'%(min(nc),max(nc),min(bk),max(bk)))
# 4. rings
w=v=9
for M in (8,9,10):
    for lam,g,m,phi,th in ROWS[::3]+[[.15625,.82,.03,0,0],[0.,.54,.03,0,0]]:
        for sU in ((1,-1) if phi else (1,)):
            e={(bc,q):low(H,odd==q) for bc in (1,-1) for H,odd in [fermi(M,np.ones(M),2*g*np.ones(M),4*lam*sU*np.ones(M),bc)] for q in (0,1)}
            for q in (0,1): a,b=e[1 if q else -1,q],e[-1 if q else 1,q]; w=min(w,min(a[1],b[0])-a[0]-m)                       # fixed parity, both boundary conditions
            v=min(v,e[1,0][0]-e[1,1][0],e[-1,1][0]-e[-1,0][0])
say(w>0,'rings of 8, 9, 10 sites, fixed parity: smallest (gap over both boundary conditions - m) %.3f'%w); say(v>0,'rings of 8, 9, 10 sites, fixed boundary condition: the lowest level of the wrong parity is at least %.3f above the ground state'%v)
print('RESULT exact_tests '+('OK' if good else 'FAIL')); sys.exit(not good)
