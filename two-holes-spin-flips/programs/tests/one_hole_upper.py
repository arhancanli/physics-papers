# test of the lower bound for one hole: e(lam0) holds for lam=0 too, so e+J must lie below every variational energy of one hole at lam=0 in the infinite plane.
# trial states: all configurations reached by at most n hops, momentum 0 (hole on both sublattices, relative sign +), usage: one_hole_upper.py n CERTDIR
import sys, glob, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
n=int(sys.argv[1]); D=[(1,0),(-1,0),(0,1),(0,-1)]
def hop(F,d):
    G=set(F)
    if d in G: G.discard(d)
    else: G.add((0,0))
    return frozenset((x-d[0],y-d[1]) for x,y in G)
ix={frozenset():0}; lev=[frozenset()]
for l in range(n):
    nw=[]
    for F in lev:
        for d in D:
            G=hop(F,d)
            if G not in ix: ix[G]=len(ix); nw.append(G)
    lev=nw
r=[];c=[];b=np.zeros(len(ix))
for F,i in ix.items():
    b[i]=sum((x+a,y+e) not in F and (x+a,y+e)!=(0,0) for x,y in F for a,e in D)
    for d in D:
        j=ix.get(hop(F,d))
        if j is not None: r.append(i); c.append(j)
T=sp.csr_matrix((np.ones(len(r)),(r,c)),shape=(len(ix),)*2); assert abs(T-T.T).max()==0
print('list',len(ix)); bad=0; mn=9
for f in sorted(glob.glob(sys.argv[2]+'/c_*.txt'),key=lambda f:[float(x) for x in f.split('/c_')[1][:-4].split('_')]):
    w=[float(x) for x in open(f).readline().split()]; J=w[2]
    up=sl.eigsh(sp.diags(2*J+J/2*b)-T,k=1,which='SA',tol=1e-9)[0][0]; bad+=up<w[5]+J; mn=min(mn,up-w[5]-J)
    print('lam0 %.2f J %.2f certified lower bound %.5f  variational energy at lam=0 %.5f  distance %.5f'%(w[3],J,w[5]+J,up,up-w[5]-J))
print('RESULT smallest distance %.5f violations %d'%(mn,bad))
