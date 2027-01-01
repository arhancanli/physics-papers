# which pair functions give the published state?  for translation-invariant g: w(D) * fermion sign * orientation must be equal
# for two coverings that differ by the reversal of one hexagon
from kag import *
import numpy as np
T=Torus(2,3); V=T.V; full=packings(V,T.bonds,V//2); ps=[psign(D) for D in full]
side=[{z:T.bonds[e][0] for e in D for z in e} for D in full]
ix={tuple(sorted(s.items())):i for i,s in enumerate(side)}; pairs=set()
for i,s in enumerate(side):
    for h in T.hex:
        t=dict(s)
        for z in h: t[z]=[k for k,tr in enumerate(T.tri) if z in tr and k!=s[z]][0]
        j=ix.get(tuple(sorted(t.items())))
        if j is not None: pairs.add((min(i,j),max(i,j)))
pairs=sorted(pairs); I=np.array([p[0] for p in pairs]); K=np.array([p[1] for p in pairs])
bl=list(T.bonds); bi={e:n for n,e in enumerate(bl)}; idx=np.array([[bi[e] for e in D] for D in full]); ps=np.array(ps)
def spread(g):
    w=ps*np.prod(g[idx],axis=1); return abs(w[I]/w[K]-1).max()
up=np.array([T.bonds[e][0]%2==0 for e in bl]); ty=np.array([e[0]%3 for e in bl])
def inv(al,be): return np.where(up,np.array(al)[ty],np.array(be)[ty]).astype(complex)
print("pairs of coverings",len(pairs)," K: largest deviation",spread(np.array([T.bonds[e][1] for e in bl],complex)))
for name,al,be in(("uniform",[1]*3,[1]*3),("up +, down -",[1]*3,[-1]*3),("up i, down 1",[1j]*3,[1]*3),("one down bond -",[1]*3,[-1,1,1])): print(name,"%.3f"%spread(inv(al,be)))
best=min(spread(inv(np.exp(1j*np.array(a)*np.pi/12),[1]*3)) for a in itertools.product(range(24),repeat=3))
print("ratios up/down = multiples of 15 degrees: smallest value of the largest deviation %.3f"%best)
print("peak MB",peak())
