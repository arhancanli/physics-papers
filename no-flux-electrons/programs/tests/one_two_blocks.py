# Independent check of J_0, Delta, c_0: exact lowest levels of TWO blocks (10 sites) joined by one bond, uniform contact orbital, all 25 hops -lam.
import numpy as np, itertools, resource, scipy.sparse as sp, scipy.sparse.linalg as sl
n=10
def M(t,lam):
    m=np.zeros((n,n))
    for x in range(n):
        for y in range(n):
            if x==y: continue
            if x//5==y//5: m[x,y]=-t*(1 if (x-y)%5 in (1,4) else -1)
            else: m[x,y]=-lam
    return m
def hop(k,m):
    b=[sum(1<<i for i in c) for c in itertools.combinations(range(n),k)]; I={v:i for i,v in enumerate(b)}; r=[];c=[];d=[]
    for j,v in enumerate(b):
        for y in range(n):
            if v>>y&1:
                v1=v^(1<<y); s1=bin(v&((1<<y)-1)).count('1')
                for x in range(n):
                    if not v1>>x&1 and m[x,y]!=0:
                        r.append(I[v1|1<<x]);c.append(j);d.append(m[x,y]*(-1)**(s1+bin(v1&((1<<x)-1)).count('1')))
    return b,sp.csr_matrix((d,(r,c)),shape=(len(b),)*2)
def low(k,t,U,lam,num):
    b,h=hop(k,M(t,lam)); N=len(b); occ=np.array([[v>>x&1 for x in range(n)] for v in b])-.5
    dg=(-U*(occ@occ.T)).ravel()
    op=sl.LinearOperator((N*N,N*N),matvec=lambda v:(lambda V:(h@V+(h@V.T).T).ravel()+dg*v)(v.reshape(N,N)),dtype=float)
    return np.sort(sl.eigsh(op,k=num,which='SA',tol=1e-13,ncv=40)[0])
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from one_block5 import run
for t,U in ((1.,20.),(1.,40.)):
    J0,D=run(t,U)[:2]
    for lam in (.08,.04):
        e0=low(5,t,U,0.,1)[0]; e10=low(5,t,U,lam,2)-e0; e8=low(4,t,U,lam,1)[0]-e0
        J=(e10[1]-e10[0])/lam**2; Dl=2*(e8-e10.mean())/(e10[1]-e10[0])
        print(f"U/t={U/t:.0f} lam={lam}: J_0 from levels {J:.5f} (formula {J0:.5f}); Delta {Dl:.5f} (formula {D:.5f})",flush=True)
print("RESULT done, MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
