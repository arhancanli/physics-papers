#!/usr/bin/env python3
# Check of the signs s_1, s_2 of Proposition 6.5 by full enumeration of coverings
# (no algebra over F_2, shares nothing with signs.py). A covering gives each site (edge of the honeycomb
# net of triangles) to one of its two triangles; each triangle takes an even number of sites. Vectors are functions
# on coverings. A hop is the linear map V_new V_old^{-1} of a disc N: coverings are grouped by everything outside N,
# the amplitude a(outside) is read off vec = a * sign(old path), refused if it is not constant on a group, and
# a * sign(new path) is written on the coverings with the unpaired site moved.
import itertools, random, resource, sys
import numpy as np
DIR=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
add=lambda p,q:(p[0]+q[0],p[1]+q[1])
def triangles(pts): return {frozenset((p,add(p,DIR[d]),add(p,DIR[(d+1)%6]))) for p in pts for d in range(6)}
def sites(tri):
    s={}
    for t in sorted(tri,key=sorted):
        for e in itertools.combinations(sorted(t),2): s.setdefault(frozenset(e),[]).append(t)
    return s
S=4; I=[(x,y) for x in range(S+1) for y in range(S+1-x)]
TR=sorted(triangles(I),key=sorted); ST=sites(TR); T_ID={t:i for i,t in enumerate(TR)}
INNER=sorted((e for e,v in ST.items() if len(v)==2),key=sorted); LEGS=sorted((e for e,v in ST.items() if len(v)==1),key=sorted)
BIT={e:i for i,e in enumerate(INNER)}; assert len(INNER)<=63
def coverings(unp,legin):
    par=0
    for e in legin: par^=1<<T_ID[ST[e][0]]
    free=[e for e in INNER if e not in unp]; last={}
    for k,e in enumerate(free):
        for t in ST[e]: last[t]=k
    st=[(par,0)]
    for k,e in enumerate(free):
        a,b=ST[e]; A,B=1<<T_ID[a],1<<T_ID[b]; need=(A if last[a]==k else 0)|(B if last[b]==k else 0)
        st=[(q,w) for p,u in st for q,w in ((p^A,u|1<<BIT[e]),(p^B,u)) if not q&need]
    return np.array([u for p,u in st],dtype=np.uint64)          # bit 1: used in the first triangle of ST[e]
def parity(a):
    a=a.copy()
    for s in (32,16,8,4,2,1): a^=a>>np.uint64(s)
    return (a&np.uint64(1)).astype(np.int8)
def sign(D,unp,path):                                            # (-1)^(steps of the path used in the triangle on their left)
    m=0; c=0
    for p,q in zip(path,path[1:]):
        e=frozenset((p,q))
        if e in unp: continue
        d=DIR.index((q[0]-p[0],q[1]-p[1])); L=frozenset((p,q,add(p,DIR[(d+1)%6])))
        m^=1<<BIT[e]; c^=(0 if ST[e][0]==L else 1)
    return 1-2*(parity(D&np.uint64(m))^c)
def hop(vec,D0,u0,D1,u1,IN,old,new):
    tr=triangles(IN); inside=sum(1<<BIT[e] for e in INNER if ST[e][0] in tr and ST[e][1] in tr)
    out=np.uint64((1<<63)-1-inside); assert all(e in u1 or ST[e][0] in tr and ST[e][1] in tr for e in u0)
    k0,inv0=np.unique(D0&out,return_inverse=True); a=vec*sign(D0,u0,old); hi=np.full(len(k0),-9); lo=np.full(len(k0),9)
    np.maximum.at(hi,inv0,a); np.minimum.at(lo,inv0,a)
    if (hi!=lo).any(): raise ValueError("not in the range of V_old")
    k1=D1&out; pos=np.searchsorted(k0,k1); assert (k0[np.minimum(pos,len(k0)-1)]==k1).all()
    return hi[pos]*sign(D1,u1,new)
def walk(rng,a,allowed,goal):                                    # random simple path inside `allowed` to a point of goal
    while True:
        p=[a]
        while p[-1] not in goal:
            nb=[add(p[-1],d) for d in DIR if add(p[-1],d) not in p and (add(p[-1],d) in allowed or add(p[-1],d) in goal)]
            if not nb: break
            p.append(rng.choice(nb))
        if p[-1] in goal: return p
IN={(1,2):[p for p in I if p[1]<=1],(2,3):[p for p in I if p[0]+p[1]>=S-1],(3,1):[p for p in I if p[0]<=1]}
IN={**IN,**{(b,a):v for (a,b),v in IN.items()}}
CORNER={1:(0,0),2:(S,0),3:(0,S)}
def rim(pts): return {add(p,d) for p in pts for d in DIR}-set(pts)
def inN(e,pts): t=triangles(pts); return ST[e][0] in t and ST[e][1] in t
def near(b):
    o=[k for k in (1,2,3) if k!=b]; third=IN[tuple(o)]
    f=[p for p in I if p in IN[(b,o[0])] and p in IN[(b,o[1])] and p not in third and (p==CORNER[b] or p in [add(CORNER[b],d) for d in DIR])]
    t=triangles(third)
    e=[x for x in INNER if inN(x,IN[(b,o[0])]) and inN(x,IN[(b,o[1])]) and not (ST[x][0] in t or ST[x][1] in t)]
    return e,f
def trial(rng,kind):
    sp,vi='s' in kind,'v' in kind; e={};f={};l={};m={};g={}
    for b in (1,2,3):
        E,F=near(b); e[b]=rng.choice(E); f[b]=rng.choice(F); l[b]=walk(rng,f[b],set(I),rim(I)) if vi else [f[b]]
    for i,j in ((2,1),(3,2),(1,3)):
        m[i,j]=walk(rng,f[j],set(IN[i,j]),rim(IN[i,j])) if vi else [f[j]]
        g[i,j]=walk(rng,f[i],set(IN[i,j]),{f[j]}) if vi else [f[j]]
    res=[]
    for charges,hops in (((1,),((2,1),(3,2),(1,3))),((1,2),((3,2),(2,1),(1,3)))):
        at=list(charges); U=lambda a: frozenset(e[b] for b in a) if sp else frozenset()
        legin=[x for x in LEGS if rng.random()<.5]
        if (len(INNER)-len(U(at))+len(legin))%2: legin=legin[1:] if legin else [LEGS[0]]
        u=U(at); D=coverings(u,legin); v=np.ones(len(D),int)
        if vi:
            for b in at: v=v*sign(D,u,l[b])
        v0,D00=v,D
        for i,j in hops:
            at[at.index(j)]=i; u1=U(at); D1=coverings(u1,legin) if sp else D
            v=hop(v,D,u,D1,u1,IN[i,j],m[i,j],g[i,j]+m[i,j][1:]); D,u=D1,u1
        o0,o1=np.argsort(D00),np.argsort(D); assert (D00[o0]==D[o1]).all()
        q=set((v[o1]*v0[o0]).tolist()); assert len(q)==1,"final vector is not a multiple of the first one"
        res.append(q.pop())
    return res[0],res[1],len(D)
if __name__=="__main__":
    rng=random.Random(20270101); n=int(sys.argv[1]) if len(sys.argv)>1 else 12
    print("triangles",len(TR),"sites",len(INNER),"legs",len(LEGS),"interior hexagons",len(I))
    for kind in ("s","v","sv"):
        r=[trial(rng,kind) for _ in range(n)]
        print(kind,"kappa = s1/s2:",sorted(set(a*b for a,b,_ in r)),"  pairs (s1,s2) seen:",sorted(set((a,b) for a,b,_ in r)),"  trials",n,"  coverings",r[0][2])
    # controls: a vison hop on a vector without vison, and with the site path moved across the unpaired site, must be refused
    bad=0
    for _ in range(n):
        D=coverings(frozenset(),LEGS[:len(INNER)%2]); w=walk(rng,CORNER[1],set(IN[1,2]),rim(IN[1,2])); w2=walk(rng,CORNER[2],set(IN[1,2]),{CORNER[1]})+w[1:]
        try: hop(np.ones(len(D),int),D,frozenset(),D,frozenset(),IN[1,2],w,w2)
        except ValueError: bad+=1
    print("control: vison hop on the state without vison refused in",bad,"of",n)
    print("peak MB %.0f"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))
