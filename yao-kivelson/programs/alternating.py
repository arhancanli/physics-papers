"""Star lattice on small tori: chirality +1 on up and -1 on down triangles (every outer bond mismatched) with ALL vortex sets allowed by prod v = prod chi, up to translations, and all four
boundary conditions. Prints the lowest physical energy minus that of the vortex-free states. Conventions: class T of small_tori.py.
Usage: python3 alternating.py L1 L2 x1 x2 ..."""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import sys, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, itertools
from small_tori import T, vacuum, HOL
L1,L2=int(sys.argv[1]),int(sys.argv[2]); S=T(L1,L2); n=S.n; chi=np.tile([1,-1],n); want=(-1)**n
shift=[[S.c(i+a,j+b) for i in range(L1) for j in range(L2)] for a in range(L1) for b in range(L2)]
sets=[]
for m in range(1<<n):
    if (-1)**bin(m).count('1')!=want: continue
    if all(m<=sum(1<<s[p] for p in range(n) if m>>p&1) for s in shift): sets.append(m)
F=[(m,S.gauge(chi,np.array([-1 if m>>p&1 else 1 for p in range(n)]),h)) for m in sets for h in HOL]
for x in map(float,sys.argv[3:]):
    E0=vacuum(S,x); base=S.A(x,chi,np.zeros(3*n)); E=[]; oj,ok=S.out.T
    for a in range(0,len(F),256):
        s=np.array([f[1] for f in F[a:a+256]]); A=np.repeat(base[None],len(s),0); A[:,oj,ok]=2*x*s; A[:,ok,oj]=-2*x*s; E+=list(-np.abs(np.linalg.eigvalsh(1j*A)).sum(1)/4)
    best=(9e9,)
    for q in np.argsort(E):                                       # vacuum energies in increasing order; the parity rule can only raise them
        if E[q]>best[0]+1e-9: break
        best=min(best,(S.low(x,chi,F[q][1]),F[q][0]))
    v=[divmod(p,L2) for p in range(n) if best[1]>>p&1]; print('RESULT %dx%d x=%.2f alternating chirality, %d vortex sets x 4: lowest minus vortex-free %+.6f, n=%d, vortices %s'%(L1,L2,x,len(sets),best[0]-E0,3*n+len(v),v),flush=True)
