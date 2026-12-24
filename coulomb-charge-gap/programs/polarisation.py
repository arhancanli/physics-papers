# Test of Lemma 4.3 (polarisation energy with local cost) on neutral one-electron atoms on a line: 7 grid points per atom, soft 1/r between all charges, an outside charge.
# Floating point. The lemma says E(h+v) >= E(h) + <v> - (1/g) max_s <|grad v|^2>_s / g with g = smallest gap along the path h + s v.
import resource, sys
import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh
soft=lambda r:1/np.sqrt(r*r+1)
def atom_chain(M,empty,s,p=7,h=.8):
    t=.5/h**2; x=(np.arange(p)-(p-1)/2)*h; R=(p+empty)*h; pos=np.arange(M)*R; K=2*t*np.eye(p)-t*(np.eye(p,k=1)+np.eye(p,k=-1)); sh=lambda a,*ax:a.reshape([p if i in ax else 1 for i in range(M)]); diag=np.zeros((p,)*M); one=[]
    for c in range(M):
        v=soft(pos[c]+R)-soft(pos[c]+x+R); one.append(v); diag=diag+sh(-soft(x)+s*v,c)                 # outside unit charge at -R
        for e in range(c+1,M): d=pos[e]-pos[c]; diag=diag+sh(soft(d)-soft(d+x)[None,:]-soft(d-x)[:,None]+soft(d+x[None,:]-x[:,None]),c,e)
    def op(y):
        v=y.reshape((p,)*M); w=diag*v
        for c in range(M): w=w+np.moveaxis(np.tensordot(K,v,axes=(1,c)),0,c)
        return w.ravel()
    e,u=eigsh(LinearOperator((p**M,)*2,matvec=op,dtype=float),k=2,which='SA',tol=1e-10,v0=np.ones(p**M)); i=np.argsort(e); g=np.abs(u[:,i[0]]).reshape((p,)*M); mean=grad=0.
    for c in range(M): b=np.moveaxis(g,c,0).reshape(p,-1); mean+=((b*b).sum(1)*one[c]).sum(); grad+=(t*(b[1:]*b[:-1]).sum(1)*np.diff(one[c])**2).sum()
    return e[i[0]],e[i[1]]-e[i[0]],mean,grad
ok=True
for empty in (0,3):
    for M in (1,2,3,4,5):
        path=[atom_chain(M,empty,s) for s in (0.,.25,.5,.75,1.)]; g=min(q[1] for q in path); loss=path[0][0]+path[0][2]-path[-1][0]; bound=max(q[3] for q in path)/g**2; ok&=-1e-9<=loss<=bound
        print('CHAIN %d empty points, %d atoms: gap %.4f, polarisation energy %.6f, bound %.6f'%(empty,M,g,loss,bound))
print('RESULT',('PASS' if ok else 'FAIL')); m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss; print('memory %d MB'%(m/(1e6 if sys.platform=='darwin' else 1e3)),file=sys.stderr)
