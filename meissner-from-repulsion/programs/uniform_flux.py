#!/usr/bin/env python3
"""Floating point test of the lemma on one flux in every cell, at small lambda: an even and an odd plaquette (8 sites, U = 2, one bond
of four hops with the signs (-1)^j), the same flux in both, mu = c_1 lambda^2/2 (the best value for one bond). Printed: the shortfall
  max(0, 2G(flux) + E(0) - E(flux)) / flux^2 ,   G = what one plaquette gains alone, any number of electrons.
The lemma says that it tends to 0 with lambda. The worst flux is where the broken pair (three electrons) has nearly the energy 0."""
import numpy as np, itertools, resource, sys, time
import scipy.sparse as sp, scipy.sparse.linalg as sl
t0=time.time(); sq=[(0,1),(1,2),(2,3),(3,0)]
conf=lambda n,k:[sum(1<<i for i in c) for c in itertools.combinations(range(n),k)]
cnt=lambda x:bin(x).count('1')
def hop(n,k,ed):
    cf=conf(n,k); ix={c:i for i,c in enumerate(cf)}; r=[];q=[];v=[]
    for s,c in enumerate(cf):
        for i,j,t,th in ed:
            for a,b,p in ((i,j,th),(j,i,-th)):                                   # a*_a a_b with the phase p
                if c>>b&1 and not c>>a&1:
                    d=c^(1<<b); r.append(ix[d|1<<a]); q.append(s); v.append(-t*np.exp(1j*p)*(-1)**(cnt(c&((1<<b)-1))+cnt(d&((1<<a)-1))))
    return sp.csr_matrix((v,(r,q)),shape=(len(cf),)*2,dtype=complex)
def ham(n,u,d,ed,w):                                                             # w_j = site energy added to N-n
    A,B=hop(n,u,ed),hop(n,d,ed); H=sp.kron(A,sp.identity(B.shape[0]))+sp.kron(sp.identity(A.shape[0]),B)
    oc=lambda k:np.array([[c>>i&1 for i in range(n)] for c in conf(n,k)],dtype=float)
    a,b=oc(u),oc(d); return (H+sp.diags((2*(a-.5)@(b-.5).T+(a@w)[:,None]+(b@w)[None,:]-np.sum(w)).ravel())).tocsr()
ring=lambda p,o=0:[(i+o,j+o,1.,p/4) for i,j in sq]
e=lambda u,d,p=0.:np.linalg.eigvalsh(ham(4,u,d,ring(p),np.zeros(4)).toarray())[0]
e0=e(2,2); nu=(e(1,1)-e0)/2; c1=-37.2084
G=lambda p:min(0,min(e(u,d,p)+nu*(u+d-4)-e0 for u in range(5) for d in range(u+1)))
def E(lam,p):
    w=(nu+c1*lam**2/2)*np.array([1.]*4+[-1.]*4); ed=ring(p)+ring(p,4)+[(i,i+4,lam*(-1)**i,0.) for i in range(4)]
    return min(sl.eigsh(ham(8,u,d,ed,w),k=1,which='SA',tol=1e-11,ncv=40)[0][0] for u,d in ((4,4),(3,3),(4,3),(5,4),(5,3)))-2*e0
F=(.01,.02,.03,.04,.05,.078); top=[]
for lam in (.004,.002,.001,.0005):
    z=E(lam,0.); s=[max(0.,(2*G(p)+z-E(lam,p))/p**2) for p in F]; top.append(max(s))
    print("lambda %.4f: shortfall at the fluxes %s: %s"%(lam,F," ".join("%.3f"%x for x in s)),flush=True)
print("largest shortfalls %s: %s"%(" ".join("%.3f"%x for x in top),"each at most half of the one before: yes" if all(b<=a/2 for a,b in zip(top[1:],top[2:])) else "no decrease: BAD"))
m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=="darwin" else 1e3); print("time %d s, peak MB %d%s"%(time.time()-t0,m," STOP" if m>280 else ""))
