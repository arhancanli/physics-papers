"""Star lattice on the 3x3 torus: lowest physical state with defects over ALL flux patterns and boundary conditions (not a search).
There are 2^18 chirality patterns and 2^9 vortex patterns with prod v = prod chi, so 2^26 flux patterns, and 4 boundary conditions for each: 2^28 sectors.
The patterns are reduced by the 9 translations, the 12 operations of the point group (a mirror acts together with time reversal) and time reversal; the orbit sizes must add up to 2^26.
For every orbit and boundary condition the vacuum energy -Tr|iA|/4 is computed. A physical state of the sector is not lower than that, so the parity rule is evaluated in the order of increasing
vacuum energy until the vacuum energy exceeds the best physical energy found. Conventions and parity rule: class T of small_tori.py.
The vacuum energies are computed by tracenorm.c if it has been compiled to tracenorm.so, otherwise by numpy (much slower); the parity rule and the final energies always come from small_tori.py.
Usage: python3 torus_3x3_all.py x1 x2 ... ; one process, one thread (more with THREADS=k in the environment)."""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import os
for v in ('VECLIB_MAXIMUM_THREADS','OPENBLAS_NUM_THREADS','OMP_NUM_THREADS'): os.environ[v]='1'
import sys, time, ctypes, numpy as np
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from small_tori import T, vacuum, HOL
t0=time.time(); S=T(3,3); n=9; c=S.c
corner=[[] for _ in range(18)]
for p in range(n):
    for t in S.tp[p]: corner[t].append(p)
index={frozenset(k):t for t,k in enumerate(corner)}; assert len(index)==18
# --- symmetry group as permutations of the 9 points and 18 triangles
def compose(f): return [c(*f(i,j)) for i in range(3) for j in range(3)]
rot=lambda i,j:(-j,i+j); mir=lambda i,j:(j,i)
G=set()
for r in range(6):
    for m in (0,1):
        for a in range(3):
            for b in range(3):
                def f(i,j):
                    if m: i,j=mir(i,j)
                    for _ in range(r): i,j=rot(i,j)
                    return i+a,j+b
                G.add(tuple(compose(f)))
G=sorted(G); assert len(G)==108
def triperm(g): return [index[frozenset(g[p] for p in corner[t])] for t in range(18)]
# code: bits 0..17 = triangles with chi=-1, bits 18..26 = vortices
def tables(g):
    bit=triperm(g)+[18+q for q in g]; tab=[]
    for k in range(3):
        z=np.zeros(512,np.uint32)
        for b in range(9): z|=np.where((np.arange(512)>>b)&1,np.uint32(1<<bit[9*k+b]),np.uint32(0)).astype(np.uint32)
        tab.append(z)
    return tab
TAB=[tables(g) for g in G]; FLIP=np.uint32((1<<18)-1)
act=lambda tab,x: tab[0][x&511]|tab[1][(x>>9)&511]|tab[2][x>>18]
par=np.array([bin(i).count('1')&1 for i in range(512)],np.uint8)
rng=np.random.default_rng(7); perm=rng.permutation(108); keep=[]; total=0      # blocks of 2^21 codes, so that the memory stays below 150 MB
for a in range(0,1<<27,1<<21):
    x=np.arange(a,a+(1<<21),dtype=np.uint32); x=x[(par[x&511]^par[(x>>9)&511]^par[x>>18])==0]; total+=len(x)
    for k in perm:                                               # keep the smallest code of each orbit
        if not len(x): break
        y=act(TAB[k],x); m=(x<=y)&(x<=(y^FLIP)); x=x[m]
    keep.append(x)
reps=np.concatenate(keep); assert total==1<<26
size=np.zeros(len(reps),np.int64)
for a in range(0,len(reps),8192):
    z=reps[a:a+8192]; im=np.sort(np.array([w for tab in TAB for w in (act(tab,z),act(tab,z)^FLIP)]),0); size[a:a+8192]=1+(im[1:]!=im[:-1]).sum(0)
print('orbits %d, orbit sizes add up to %d (2^26 = %d) [%.0f s]'%(len(reps),size.sum(),1<<26,time.time()-t0),flush=True); assert size.sum()==1<<26
# --- gauge fields: strings from each point to the point 0
string=np.zeros((9,27),np.uint8)
for p in range(9):
    i,j=divmod(p,3)
    while i>0: i-=1; string[p,3*c(i,j)]^=1
    while j>0: j-=1; string[p,3*c(i,j)+1]^=1
def fields(codes):
    chi=1-2*((codes[:,None]>>np.arange(18,dtype=np.uint32))&1).astype(np.int64); v=1-2*((codes[:,None]>>np.arange(18,27,dtype=np.uint32))&1).astype(np.int64)
    bad=(np.prod(chi[:,S.tp],2)*v<0).astype(np.uint8); s=1-2*((bad@string)&1).astype(np.int64)
    assert (np.prod(s[:,S.star],2)*np.prod(chi[:,S.tp],2)==v).all(); return chi,v,s
hs=np.ones((4,27),np.int64)
for k,h in enumerate(HOL):
    for a in (0,1):
        if h[a]: hs[k,S.loop[a]]*=-1
tt,tj,tk=S.tri[:,0],S.tri[:,1],S.tri[:,2]; oj,ok=S.out.T
def spec(chi,s,X):                                               # vacuum energy and smallest positive eigenvalue
    A=np.zeros((len(chi),54,54)); A[:,tj,tk]=2.*chi[:,tt]; A[:,tk,tj]=-2.*chi[:,tt]; A[:,oj,ok]=2*X*s; A[:,ok,oj]=-2*X*s
    e=np.sqrt(np.maximum(np.linalg.eigvalsh(np.swapaxes(A,1,2)@A),0)); return -e.sum(1)/4,e[:,0]
LIB=os.path.join(os.path.dirname(os.path.abspath(__file__)),'tracenorm.so'); lib=ctypes.CDLL(LIB) if os.path.exists(LIB) else None
i32=lambda z:np.ascontiguousarray(z,np.int32); i8=lambda z:np.ascontiguousarray(z,np.int8); ptr=lambda z:z.ctypes.data_as(ctypes.c_void_p); TB,OB=i32(S.tri[:,:3]),i32(S.out)
def fast(chi,s,X):
    e=np.zeros(len(chi)); a,b=i8(chi),i8(s); assert lib.vacuum_energies(ctypes.c_long(len(a)),54,54,ptr(TB),27,ptr(OB),18,ptr(a),ptr(b),ctypes.c_double(X),ptr(e))==0; return e
def work(a):
    q,X=a; chi,v,s=fields(reps[q:q+256]); return np.array([fast(chi,s*hs[k],X) if lib else spec(chi,s*hs[k],X)[0] for k in range(4)])
def ndef(chi,v): return (v<0).sum(-1)+(chi[...,S.out[:,0]//3]!=chi[...,S.out[:,1]//3]).sum(-1)
# --- control: the set of four vacuum energies is the same for all images of a pattern, and agrees with small_tori.py
w=0
for _ in range(40):
    code=np.array([reps[rng.integers(len(reps))]],np.uint32); g=TAB[rng.integers(108)]; im=np.concatenate([code,act(g,code),act(g,code)^FLIP]); chi,v,s=fields(im)
    lev=[]
    for q in range(3): lev.append(sorted(S.low(.77,chi[q],s[q]*hs[k]) for k in range(4)))
    w=max(w,np.ptp(np.array(lev),0).max())
if lib:
    chi,v,s=fields(reps[rng.integers(0,len(reps),400)]); d=max(abs(fast(chi,s*hs[k],1.3)-spec(chi,s*hs[k],1.3)[0]).max() for k in range(4)); print('CONTROL compiled routine against numpy on 1600 fields: %.1e'%d,flush=True); assert d<1e-6
print('CONTROL physical energies of 40 random patterns and two images each differ by at most %.1e'%w,flush=True); assert w<1e-9
nd=np.concatenate([ndef(*fields(reps[a:a+8192])[:2]) for a in range(0,len(reps),8192)]); print('orbits without defects: %d; largest n %d'%((nd==0).sum(),nd.max()),flush=True)
pool=ThreadPoolExecutor(int(os.environ.get('THREADS','1')))
for X in map(float,sys.argv[1:]):
    E0=vacuum(S,X); E=np.concatenate(list(pool.map(work,[(q,X) for q in range(0,len(reps),256)])),1); E[:,nd==0]=9e9    # shape 4 x orbits
    order=np.argsort(E,axis=None); best=[]; tested=0; low=9e9; below=0
    for z in order:
        k,q=divmod(int(z),len(reps))
        if E[k,q]>max(low,E0)+1e-6: break
        tested+=1; chi,v,s=fields(reps[q:q+1]); y=S.low(X,chi[0],s[0]*hs[k]); low=min(low,y)
        if y<E0-1e-9: below+=int(size[q])
        best.append((y-E0,int(nd[q]),int((v[0]<0).sum()),int(reps[q]),HOL[k]))
    best.sort(); r=best[0]; chi,v,s=fields(np.array([r[3]],np.uint32))
    dist=[best[0]]
    for b in best:
        if b[0]>dist[-1][0]+1e-7: dist.append(b)
    print('RESULT 3x3 x=%.2f all 2^28 sectors: lowest physical state with defects minus vortex-free %+.6f, n=%d (%d vortices, %d mismatched bonds), chi up %s down %s, vortices %s | sectors below the vortex-free states: %d of %d | parity evaluated %d times | next levels %s [%.0f s]'%(
        X,r[0],r[1],r[2],r[1]-r[2],chi[0][::2].tolist(),chi[0][1::2].tolist(),[divmod(int(p),3) for p in np.nonzero(v[0]<0)[0]],below,1<<28,tested,[(round(b[0],6),b[1]) for b in dist[1:4]],time.time()-t0),flush=True)
print('EXIT 0')
