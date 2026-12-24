# upper bounds of the largest eigenvalue lambda(M) of sum T_b on the 2x3x3 cluster (33 bonds, 18 sites, free boundary) by Collatz-Wielandt with a positive vector;
# hence 2G(rho) <= hull/33 and the range of the chemical potential at rho = 1/4. Memory below 100 MB.
import numpy as np,itertools,json,os
from math import comb
dims=(2,3,3);s=list(itertools.product(*[range(d) for d in dims]));ix={t:i for i,t in enumerate(s)};n=len(s)
B=[(ix[t],ix[tuple(t[k]+(k==j) for k in range(3))]) for t in s for j in range(3) if t[j]+1<dims[j]]
assert len(B)==33
lam=[0.]
for M in range(1,10):
    st=np.array([sum(1<<i for i in c) for c in itertools.combinations(range(n),M)],dtype=np.int32);st.sort()
    P=[]
    for a,b in B:
        m=np.nonzero(((st>>a)^(st>>b))&1)[0].astype(np.int32);P.append((m,np.searchsorted(st,st[m]^((1<<a)|(1<<b))).astype(np.int32)))
    v=np.ones(len(st))
    def mul(v):
        w=np.zeros_like(v)
        for m,c in P: w[m]+=v[c]
        return w
    for it in range(400):
        w=mul(v)+3*v;w/=w.max()
        if np.abs(w-v).max()<1e-13: break
        v=w
    lam.append(float((mul(v)/v).max()*(1+1e-12)));lo=float(v@mul(v)/(v@v));print(M,len(st),'lambda in [%.7f, %.7f]'%(lo,lam[-1]))
full=[lam[min(M,18-M)] for M in range(19)]
def hull(x):  # smallest upper bound at mean particle number x: min over lines through two neighbouring points that majorise all points
    best=33.
    for i in range(18):
        for sl in (full[i+1]-full[i],):
            c=max(full[M]-sl*M for M in range(19));best=min(best,c+sl*x)
    return best
g6=lambda rho:3*hull(18*rho)/33      # 6G = 3 T
TR=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'trial.json')));r=.25;u=g6(r);print('6G(1/4) <= %.6f'%u)
lo=[(k-u)/(r-nu) for m,k,nu in TR if nu<r-.03];hi=[(u-k)/(nu-r) for m,k,nu in TR if nu>r+.03]
print('mu at rho=1/4 in [%.5f, %.5f] before O(1/L)'%(max(lo+[-u/r]),min(hi)))
