#!/usr/bin/env python3
"""Floating point test of Lemma 2 (open slab, no loss): an even and an odd plaquette in an open row (8 sites, U = 2, one bond of four hops, signs (-1)^j),
DIFFERENT fluxes p1, p2 in the two cells and phases w_j (mean 0 over the four sites) on the four hops. mu = mu0 * lambda^2 with any fixed mu0: no tuning.
Printed: shortfall max(0, G(p1)+G(p2) + E(0) - E(p1,p2,w)) / (p1^2+p2^2 + lambda^2 |w|^2). The lemma: it goes to 0 with lambda apart from a constant times the second term."""
import numpy as np, itertools, resource, sys, time
import scipy.sparse as sp, scipy.sparse.linalg as sl
t0=time.time(); sq=[(0,1),(1,2),(2,3),(3,0)]; rng=np.random.default_rng(3)
conf=lambda n,k:[sum(1<<i for i in c) for c in itertools.combinations(range(n),k)]
cnt=lambda x:bin(x).count('1')
def hop(n,k,ed):
    cf=conf(n,k); ix={c:i for i,c in enumerate(cf)}; r=[];q=[];v=[]
    for s,c in enumerate(cf):
        for i,j,t,th in ed:
            for a,b,p in ((i,j,th),(j,i,-th)):
                if c>>b&1 and not c>>a&1:
                    d=c^(1<<b); r.append(ix[d|1<<a]); q.append(s); v.append(-t*np.exp(1j*p)*(-1)**(cnt(c&((1<<b)-1))+cnt(d&((1<<a)-1))))
    return sp.csr_matrix((v,(r,q)),shape=(len(cf),)*2,dtype=complex)
def ham(n,u,d,ed,w):
    A,B=hop(n,u,ed),hop(n,d,ed); H=sp.kron(A,sp.identity(B.shape[0]))+sp.kron(sp.identity(A.shape[0]),B)
    oc=lambda k:np.array([[c>>i&1 for i in range(n)] for c in conf(n,k)],dtype=float)
    a,b=oc(u),oc(d); return (H+sp.diags((2*(a-.5)@(b-.5).T+(a@w)[:,None]+(b@w)[None,:]-np.sum(w)).ravel())).tocsr()
ring=lambda p,o=0:[(i+o,j+o,1.,p/4) for i,j in sq]
e=lambda u,d,p=0.:np.linalg.eigvalsh(ham(4,u,d,ring(p),np.zeros(4)).toarray())[0]
e0=e(2,2); nu=(e(1,1)-e0)/2; c1=-37.2084
G=lambda p:min(0,min(e(u,d,p)+nu*(u+d-4)-e0 for u in range(5) for d in range(u+1)))
SEC=((4,4),(3,3),(4,3),(5,4),(5,3),(5,5),(4,2))
def E(lam,p1,p2,w,mu0):
    s=(nu+mu0*lam**2)*np.array([1.]*4+[-1.]*4); ed=ring(p1)+ring(p2,4)+[(i,i+4,lam*(-1)**i,w[i]) for i in range(4)]
    return min(sl.eigsh(ham(8,u,d,ed,s),k=1,which='SA',tol=1e-11,ncv=40)[0][0] for u,d in SEC)-2*e0
case=[]
for t in range(5):
    w=rng.normal(size=4); w-=w.mean(); w*=rng.choice([0,.02,.5])/max(1e-9,np.linalg.norm(w)); case.append((rng.choice([0.,.02,.04,.07]),rng.choice([0.,-.03,.04,-.06]),w))
case.append((.04,0.,np.zeros(4))); g=[G(c[0])+G(c[1]) for c in case]
for mu0 in (c1/2,0.):
    top=[]
    for lam in (.02,.004,.002,.001):
        z=E(lam,0.,0.,np.zeros(4),mu0); r=[max(0.,y+z-E(lam,*c,mu0))/(c[0]**2+c[1]**2+lam**2*(c[2]@c[2])+1e-300) for c,y in zip(case,g)]; top.append(max(r))
        print("mu0 %.1f lambda %.3f shortfall: %s [%d s]"%(mu0,lam," ".join("%.3f"%x for x in r),time.time()-t0),flush=True)
    print("largest: "+" ".join("%.3f"%x for x in top),flush=True)
m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6; print("peak %d MB%s"%(m," STOP" if m>280 else ""))
