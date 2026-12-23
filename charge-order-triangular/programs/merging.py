# Test of Lemma 9.5: ways back of merging hops, several defects at distance about m+1.  usage: merging.py seed count
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lattice_lr import *
def info(n):
    B=bad(n); return B,link(B,m),{t[:3]:k for k,t in enumerate(B)},{p for t in B for p in t[:3]}
def contourV(B,L,k): return frozenset(t[:3] for t,l in zip(B,L) if l==L[k])
def defects():
    """several small defects near distance m+1 of each other, in a crystal with possibly one domain"""
    n=cr[0].copy(); c=np.array([OFF+12,OFF+12])
    if rng.random()<.4:
        M=gd(I-c[0],J-c[1])<=rng.integers(1,4); n=np.where(M,cr[rng.integers(1,3)],n)
    for _ in range(rng.integers(2,7)):
        x=tuple(c+rng.integers(-9,10,2)); r=rng.random()
        if not inb(x): continue
        if r<.5: n[x]^=1
        else:
            e=D6[rng.integers(6)]; y=(x[0]+e[0],x[1]+e[1]); n[x],n[y]=n[y],n[x]
    return n.astype(np.int8)
tot=pairs=0; mx=0; viol3=violset=violF=nonear=0; hist={}
for it in range(CNT):
    n0=defects(); B0,L0,k0_,S0=info(n0)
    if len(B0)<12 or len(B0)>90: continue
    # merging hops out of n0: pick up to 3 target states, count all ways back from each
    T=[]
    for x,y in active(n0):
        for g in range(L0.max()+1):
            V={p for t,l in zip(B0,L0) if l==g for p in t[:3]}
            if x in V or y in V or not(x in S0 or y in S0): continue
            if min(min(gd(x[0]-p[0],x[1]-p[1]),gd(y[0]-p[0],y[1]-p[1])) for p in V)<=m+1: T.append((x,y)); break
    if not T: continue
    for q in rng.permutation(len(T))[:3]:
        x,y=T[q]; h=n0.copy(); h[x]=0; h[y]=1; B,L,key,S=info(h); C1=link(B,1); tot+=1
        reps=[int(np.flatnonzero(C1==o)[0]) for o in range(C1.max()+1)]; res={r:{} for r in reps}
        for a,b in active(h):
            nn=h.copy(); nn[a]=0; nn[b]=1; B2,L2,k2,S2=info(nn)
            if not(a in S2 or b in S2): continue
            for r in reps:
                z=k2.get(B[r][:3])
                if z is None: continue
                G=contourV(B2,L2,z); V={p for t in G for p in t}
                if a in V or b in V: continue
                if min(min(gd(a[0]-p[0],a[1]-p[1]),gd(b[0]-p[0],b[1]-p[1])) for p in V)>m+1: continue
                pairs+=1; Vh={p for t in contourV(B,L,r) for p in t}; nonear+=not(a in Vh or b in Vh)
                cls={C1[k] for k,t in enumerate(B) if a in t[:3] or b in t[:3]}
                if len(cls)!=1 or C1[r] in cls: violset+=1; continue
                o=cls.pop(); rest=[t for t,l in zip(B,C1) if l!=o]; LR=link(rest,m); kr=[k for k,t in enumerate(rest) if t[:3]==B[r][:3]][0]
                violset+=frozenset(t[:3] for t,l in zip(rest,LR) if l==LR[kr])!=G
                res[r][o]=res[r].get(o,0)+1
        for r in reps:
            Fg=sum(t[3]**2 for t,l in zip(B,L) if l==L[r]); s=sum(res[r].values()); violF+=2*s>Fg; mx=max(mx,s/Fg)
            for o,c in res[r].items(): viol3+=c>3; hist[c]=hist.get(c,0)+1
print("RESULT target states %d, ways back found %d; not a near hop: %d; set identity violated: %d; more than 3 per class: %d; more than F/2: %d; largest ways back/F %.3f; per class histogram %s"%(tot,pairs,nonear,violset,viol3,violF,mx,dict(sorted(hist.items()))))
sys.exit(1 if nonear or violset or viol3 or violF or not tot else 0)
