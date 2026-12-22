# Theorem 1.1 on small tori.  n_s of transverse profiles (uniform, cosine, sine, random) from exact ground states and second order
# perturbation theory, against both lower bounds of the theorem.  control: a longitudinal profile, and the bound multiplied by 4.
import os, sys
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ.setdefault(k,'1')
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from box import Box, run, profiles, finish
control='control' in sys.argv[1:]
jobs=[((3,3),n,(.05,.5,1,3.35,10,30,100)) for n in (1,2,3,5,7)]+[((3,3),9,(.05,1,3.35,16,40,150)),((3,4),4,(.5,3,20)),((4,4),4,(.5,3,20))]
jobs+=[((3,3,3),2,(.1,1,9,50)),((3,3,3),3,(.1,1,9,50)),((3,3,3),4,(1,9,50))]
if control: jobs=jobs[:6]
n=bad=four=lon=0; mx=0
for dims,N,Us in jobs:
    for U,n0,kap,g1,l1,l2,res in run(dims,N,Us,profiles(Box(dims,N))):
        t=min(v for k,v in res.items() if k[0]!='L'); n+=1; bad+=l1>t*(1+1e-9) or l2>l1*(1+1e-9); mx=max(mx,l1/t)
        four+=4*l1>t; lon+=l1>max(abs(v) for k,v in res.items() if k[0]=='L')
if control: finish('',0,'bound for a longitudinal profile violated in %d of %d cases, bound times 4 violated in %d'%(lon,n,four),lon==n and four>0)
finish('stiffness_response',bad==0,'%d cases, violations %d, largest bound/n_s %.4f'%(n,bad,mx))
