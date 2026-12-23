# Finite lemmas of Section 9, program 1: matching lemma (Koenig), near hops (2^19 windows), healing hops (search over joint configurations).
import sys
from itertools import product
sys.setrecursionlimit(100000)
gd=lambda i,j:max(abs(i),abs(j),abs(i+j))
def tris(R):
    for i in range(-R,R+1):
        for j in range(-R,R+1):
            yield ((i,j),(i+1,j),(i,j+1)); yield ((i,j),(i-1,j),(i,j-1))
def dist(T,v): return min(gd(p[0]-v[0],p[1]-v[1]) for p in T)
N=40; allT=list(tris(N+3)); sh={}
for T in allT: sh.setdefault(dist(T,(0,0)),[]).append(T)
v0=(-1,0); worst=0
for i in range(0,N+1):
    assert len(sh[i])==6*(2*i+1)
    arc=[T for T in sh[i] if dist(T,v0)==i+1]; assert len(arc)==4*(i+1)
    if i==0: continue
    byv={}
    for k,T in enumerate(sh[i-1]):
        for p in T: byv.setdefault(p,set()).add(k)
    adj=[]
    for T in arc:
        nb={(p[0]+a,p[1]+b) for p in T for a in(-1,0,1) for b in(-1,0,1) if abs(a+b)<=1}
        adj.append([k for k in {k for p in nb for k in byv.get(p,())} if all(q in nb for q in sh[i-1][k])])
    match={}
    def aug(u,seen):
        for k in adj[u]:
            if k in seen: continue
            seen.add(k)
            if k not in match or aug(match[k],seen): match[k]=u; return True
        return False
    m=sum(aug(u,set()) for u in range(len(arc))); worst=max(worst,len(arc)-m)
print("RESULT matching lemma: distances 1..%d, largest deficiency %d (needed: at most 4)"%(N,worst))
# near hops: 2^19 occupations of the 19 sites within distance 2; s2 = twice the share
D6=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]; S=[(i,j) for i in range(-2,3) for j in range(-2,3) if gd(i,j)<=2]
import numpy as np
n=np.arange(1<<19,dtype=np.int32); bit={p:((n>>k)&1).astype(np.int8) for k,p in enumerate(S)}
def tr(c): return [bit[c]+bit[(c[0]+D6[a][0],c[1]+D6[a][1])]+bit[(c[0]+D6[(a+1)%6][0],c[1]+D6[(a+1)%6][1])] for a in range(6)]
t0=tr((0,0)); F=sum((t-1).astype(np.int32)**2 for t in t0); s2=np.zeros(1<<19,np.int32)   # s2 = 2*share
for e in D6:
    act=bit[(0,0)]!=bit[e]; bad=np.any([t!=1 for t in tr(e)],axis=0); s2+=np.where(act,np.where(bad,1,2),0)
nbad=sum((t!=1).astype(np.int8) for t in t0)
g=F>0; print("RESULT near hops: largest 3*share/F = %.6f (at most 6: %s); smallest number of bad triangles at a site of a bad triangle: %d"%((3*s2[g]/2/F[g]).max(),bool(np.all(3*s2[g]<=12*F[g])),nbad[g].min()))
# healing hops
gd=lambda i,j:max(abs(i),abs(j),abs(i+j))
D6=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
add=lambda p,q:(p[0]+q[0],p[1]+q[1])
T6=lambda c:[frozenset([c,add(c,D6[a]),add(c,D6[(a+1)%6])]) for a in range(6)]
reg=lambda h:set(T6(h[0]))|set(T6(h[1]))
two=lambda h:{T for T in T6(h[0]) if h[1] not in T}; zero=lambda h:{T for T in T6(h[1]) if h[0] not in T}
def compat(hs):
    sites=sorted({p for h in hs for T in reg(h) for p in T}); k={p:i for i,p in enumerate(sites)}
    # backtrack: constraints: for every h, T in reg(h): number of particles in T of n with y,x flipped = 1
    cons=[]
    val={}
    for (y,x) in hs:
        if val.get(y,1)!=1 or val.get(x,0)!=0: return False
        val[y]=1; val[x]=0
    for (y,x) in hs:
        for T in reg((y,x)):
            cons.append((tuple(T),1-(-1 if y in T else 0)-(1 if x in T else 0)))   # sum over T of n = 1 +[y in T]-[x in T]
    free=[p for p in sites if p not in val]
    def ok(v,full=False):
        for T,s in cons:
            z=[v.get(p) for p in T]; a=sum(1 for q in z if q==1); u=sum(1 for q in z if q is None)
            if a>s or a+u<s: return False
        return True
    def rec(i,v):
        if not ok(v): return False
        if i==len(free): return True
        for b in (0,1):
            v[free[i]]=b
            if rec(i+1,v): return True
        del v[free[i]]; return False
    return rec(0,dict(val))
# joint enumeration: h0 fixed; over all jointly possible sets of healing hops sharing triangles with h0: min of sum_T 1/mult(T) over the 8 triangles of h0
from fractions import Fraction as Fr
h0=((0,0),(1,0)); B0=two(h0)|zero(h0); bad=lambda h:two(h)|zero(h)
O=[((i,j),add((i,j),e)) for i in range(-5,6) for j in range(-5,6) for e in D6]
O=[h for h in O if h!=h0 and bad(h)&B0 and compat([h0,h])]
best=[Fr(8),None]; cnt=0
def go(i,S):
    global cnt
    cnt+=1; v=sum(Fr(1,1+sum(T in bad(h) for h in S)) for T in B0)
    if v<best[0]: best[0]=v; best[1]=list(S)
    for j in range(i,len(O)):
        if compat([h0]+S+[O[j]]): go(j+1,S+[O[j]])
go(0,[])
print("RESULT healing hops: %d other hops share a triangle, %d jointly possible sets, smallest share %s"%(len(O),cnt,best[0]))
