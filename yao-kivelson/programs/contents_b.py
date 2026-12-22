"""The same 1024 contents with program B of the paper (closed walks in exact integer arithmetic, polynomial bounds proved by ball arithmetic,
program_b.py). Own enumeration, in Cartesian coordinates: contents are reduced by the rotations and mirror images of the chamber."""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import sys, os, json, itertools, math, time
os.environ['OMP_NUM_THREADS']='1'; os.environ['VECLIB_MAXIMUM_THREADS']='1'
H=os.path.dirname(os.path.abspath(__file__))
import numpy as np
from fractions import Fraction as Fr
import program_b as B
C=[B.cart(i+1/3,j+1/3) for i in range(3) for j in range(3-i)]+[B.cart(i+2/3,j+2/3) for i in range(2) for j in range(2-i)]
G=(1.5,3**.5/2)                       # centre of the chamber = the interior plaquette
def image(c,k,m):
    x,y=c[0]-G[0],c[1]-G[1]
    if m: x=-x
    a=2*math.pi*k/3; x,y=x*math.cos(a)-y*math.sin(a),x*math.sin(a)+y*math.cos(a)
    r=[q for q,z in enumerate(C) if abs(z[0]-G[0]-x)+abs(z[1]-G[1]-y)<1e-6]; assert len(r)==1; return r[0]
SYM=[[image(c,k,m) for c in C] for k in range(3) for m in (0,1)]
RING=[q for q,z in enumerate(C) if math.hypot(z[0]-G[0],z[1]-G[1])<.6]; assert len(RING)==6
NB=[(a,b) for a in range(9) for b in range(a) if abs(math.dist(C[a],C[b])-3**-.5)<1e-6]; assert len(NB)==9
def rep(ch): return max(tuple(s*ch[p[k]] for k in range(9)) for p in SYM for s in (1,-1))
m=int(sys.argv[1]) if len(sys.argv)>1 else 40
M=Fr(17321,10000)+1
def work(key):
    ch,v=key[:9],key[9]; sg=v
    for r in RING: sg*=ch[r]
    mu=B.moments(3,[C[k] for k in range(9) if ch[k]<0],B.cart(1,.5) if sg<0 else None,1,1,m)
    P,up,c=B.poly_bound(mu,M,1); return key,up
if __name__=="__main__":
    keys=sorted({rep(ch)+(v,) for ch in itertools.product((1,-1),repeat=9) for v in (1,-1)}); assert len(keys)==120
    print("START B m=%d"%m,flush=True); mu0=B.moments(1,[],None,1,1,m); Q,low,_=B.poly_bound(mu0,M,-1); out={}; t=time.time()
    for key,up in map(work,keys):                                 # one process: a lost worker of a pool would leave the loop waiting
        eps=float(Fr(27,2)*(low-up)*M); out[str(list(key))]=(int(key[9]<0),sum(key[a]!=key[b] for a,b in NB),eps)
        if len(out)%10==0: print(len(out),key,"%.5f"%eps,"%.0fs"%(time.time()-t),flush=True)
    json.dump(out,open(H+'/data/contents_b.json','w')); unif=out[str([1]*9+[1])]
    print("RESULT B: classes",len(out),"uniform control eps=%.5f (must be <=0)"%unif[2],"smallest other %.5f"%min(v[2] for k,v in out.items() if v[0]+v[1]),flush=True)
