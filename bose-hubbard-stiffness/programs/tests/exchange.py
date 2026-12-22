# Section 6.4: <(F1-F2)^2> = <sum over joint clusters of D^2> for two independent copies on a ring of 3 sites, all pairs of paths
# with T time slots (at most one hop per slot).  control: every hop counted as a cluster of its own.
import os, sys
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ.setdefault(k,'1')
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from box import finish
import numpy as np
def run(T,k,U=1.3,Lr=3,seed=5):
    rng=np.random.default_rng(seed); A={}
    for i in range(Lr): v=rng.normal(); A[i,(i+1)%Lr]=v; A[(i+1)%Lr,i]=-v
    hops=[(c,x,y) for c in (0,1) for (y,x) in A]; R=dict(n=0,Z=0.,l=0.,r=0.,F=0.,F2=0.,cr=0.,one=0.)
    def comp(ev):
        par=list(range(len(ev))); last={}; nn=[[k]*Lr,[k]*Lr]
        def f(i):
            while par[i]!=i: i=par[i]
            return i
        for i,(c,x,y) in enumerate(ev):
            for s in (x,y):
                if (nn[0][s],nn[1][s])!=(k,k): par[f(i)]=f(last[s])
            nn[c][y]-=1; nn[c][x]+=1
            for s in (x,y): last[s]=i
        D={}
        for i,(c,x,y) in enumerate(ev): D[f(i)]=D.get(f(i),0.)+(A[y,x] if c==0 else -A[y,x])
        return list(D.values())
    def rec(t,nn,ev,W):
        dev=sum(abs(v-k) for c in nn for v in c)
        if dev>2*(T-t): return
        if t==T:
            D=comp(ev); D1=[A[y,x] if c==0 else -A[y,x] for c,x,y in ev]; F=sum(A[y,x] for c,x,y in ev if c==0); d=sum(D)
            R['n']+=1; R['Z']+=W; R['l']+=W*d*d; R['r']+=W*sum(v*v for v in D); R['F']+=W*F; R['F2']+=W*F*F; R['cr']+=W*abs(d*d-sum(v*v for v in D)); R['one']+=W*sum(v*v for v in D1); return
        W=W*np.exp(-U/2*sum((v-k)**2 for c in nn for v in c)); rec(t+1,nn,ev,W)
        for c,x,y in hops:
            if nn[c][y]==0: continue
            w=W*np.sqrt((nn[c][x]+1)*nn[c][y]); m=[list(nn[0]),list(nn[1])]; m[c][y]-=1; m[c][x]+=1; rec(t+1,m,ev+[(c,x,y)],w)
    rec(0,[[k]*Lr,[k]*Lr],[],1.); Z=R['Z']; ok=abs(R['l']-R['r'])<1e-9*Z and abs(R['F'])<1e-9*Z and abs(R['l']-2*R['F2'])<1e-9*Z
    print('T=%d k=%d pairs %d <(F1-F2)^2>=%.12f <sum D^2>=%.12f 2<F1^2>=%.12f | cancelled cross terms %.3e | single hops as clusters give %.6f | %s'%(T,k,R['n'],R['l']/Z,R['r']/Z,2*R['F2']/Z,R['cr']/Z,R['one']/Z,'OK' if ok else 'FAIL'),flush=True); return ok, abs(R['l']-R['one'])/Z
if 'control' in sys.argv[1:]:
    ok,gap=run(6,1); finish('',0,'single hops as clusters: the two sides differ by %.3f'%gap,gap>1e-3)
r=[run(5,1),run(6,1),run(6,2),run(7,1)]; finish('exchange',all(x[0] for x in r),'%d of %d enumerations agree to 9 digits'%(sum(x[0] for x in r),len(r)))
