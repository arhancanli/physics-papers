# the van der Pauw value is NOT monotone in the local values: two square films of 5 x 5 patches, contacts at the corners, two meshes. Floating point.
import numpy as np; from common import *
def rv(r,m):                                    # m x m cells per patch
    s=np.kron(1/np.array(r,float),np.ones((m,m))); A,g=square(s,s,0*s); n=len(s); return value(*readings(A,[g[0,0],g[n,0],g[n,n],g[0,n]]))
DOWN=([[1,10,3,1,1],[100,100,100,1,1],[1,3,1,1,1],[100,100,100,100,100],[3,100,30,100,3]],[[1,1,1,1,1],[3,3,3,1,1],[1,1,1,1,1],[1,1,1,1,1],[1,3,3,3,1]])
UP=([[1,30,1,30,1],[100,100,1,1,1],[100,100,1,1,1],[100,100,3,100,3],[1,30,1,100,3]],[[3,3,3,1,3],[1,3,3,3,3],[1,3,3,3,3],[1,3,3,1,3],[3,3,3,1,3]])
ok=True
for name,(r,f) in (('falls',DOWN),('rises',UP)):
    r,f=np.array(r),np.array(f); q=[]
    for m in (8,32): a,b=rv(r,m),rv(r*f,m); q.append(b/a); ok&=r.min()<=a<=r.max() and (r*f).min()<=b<=(r*f).max()
    print('no patch falls, none rises more than 3 times: the van der Pauw value %s to x %.4f (40 cells), x %.4f (160 cells)'%(name,*q)); ok&=(max(q)<.51 if name=='falls' else min(q)>5.6) and abs(q[0]/q[1]-1)<.003
rng=np.random.default_rng(3); low=min(rv(7*rng.choice([1,3],(5,5)),4)/rv(7*np.ones((5,5)),4) for _ in range(200)); ok&=low>.998
print('control, uniform film at the start, 200 random threefold rises: smallest ratio %.4f (never below 1)'%low); print('monotone.py','PASSED' if ok else 'FAILED')
