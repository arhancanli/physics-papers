"""Third program g5.py (30 Dec 2026), own code, no import from the first chain (wB3s.py and shield.py had been read before).
Geometry of the rule with single steps: patch, windows, dead nodes, shields, starts. Triangular lattice of hexagon centres; triangle = frozenset of 3 points; step = frozenset of 2 points."""
import itertools,sys
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
add=lambda a,b:(a[0]+b[0],a[1]+b[1]); mul=lambda a,k:(a[0]*k,a[1]*k)
def rot(p,d):                                    # rotation by 60 d degrees: u0->u1->u2
    x,y=p
    for _ in range(d%6): x,y=-y,x+y
    return (x,y)
HEX=[(x,0) for x in range(-1,3)]+[(x,1) for x in range(-2,3)]+[(x,2) for x in range(-2,2)]+[(x,-1) for x in range(-1,4)]+[(x,-2) for x in range(0,4)]
def tris(pts):
    out=set()
    for p in pts:
        for d in range(6): out.add(frozenset((p,add(p,D[d]),add(p,D[(d+1)%6]))))
    return out
steps=lambda t:[frozenset(e) for e in itertools.combinations(sorted(t),2)]
PT={}
def patch(o,d,t):                                 # patch of the step t of the coarse edge from node o in direction d
    k=(o,d%6,t)
    if k not in PT:
        base=add(mul(o,3),mul(D[d%6],t)); PT[k]=tris([add(rot(p,d),base) for p in HEX])
    return PT[k]
def fstep(o,d,t): b=add(mul(o,3),mul(D[d%6],t)); return frozenset((b,add(b,D[d%6])))
def coarse(o,d): return [fstep(o,d,t) for t in range(3)]
def cell(o,d,t,M):
    """component of the step in its patch when the steps M are cut; returns triangles, open legs (not cut), cut legs"""
    P=patch(o,d,t); at={}
    for x in P:
        for e in steps(x): at.setdefault(e,[]).append(x)
    w=fstep(o,d,t); assert w not in M and len(at[w])==2
    st=[at[w][0]]; C={at[w][0]}
    while st:
        x=st.pop()
        for e in steps(x):
            if e in M: continue
            for y in at[e]:
                if y not in C: C.add(y); st.append(y)
    ns={}
    for x in C:
        for e in steps(x): ns[e]=ns.get(e,0)+1
    return C,{e for e in ns if ns[e]==1 and e not in M},{e for e in ns if ns[e]==1 and e in M},{e for e in ns if ns[e]==2 and e in M},{e for e in ns if e not in M}
if __name__=='__main__':
    P=patch((0,0),0,0); print('patch: hexagons',len(HEX),'triangles',len(P),'legs',len([1 for e in {e for x in P for e in steps(x)} if sum(e<=x for x in P)==1]))
    # canonical windows
    def canon(o,d,t,M):
        """window up to translation, rotation, reflection fixing the line: represented in the frame of the step"""
        C,L,cl,inn,_=cell(o,d,t,M); base=add(mul(o,3),mul(D[d%6],t)); f=lambda p:rot(add(p,mul(base,-1)),6-d%6)
        g=lambda p:(p[0]+p[1],-p[1])            # reflection in the line of u0
        A=(frozenset(frozenset(f(p) for p in x) for x in C),frozenset(frozenset(f(p) for p in x) for x in L|cl),frozenset(frozenset(f(p) for p in x) for x in inn))
        B=tuple(frozenset(frozenset(g(p) for p in x) for x in S) for S in A); return A,B,len(L),len(cl)
    line=lambda o,d,n=3:[s for m in range(n) for s in coarse(add(o,mul(D[d%6],m)),d)]
    ref={}
    for j in range(3):
        beh=[fstep((0,0),0,i) for i in range(j)]
        ref['S%d'%j]=canon((0,0),0,j,set(beh)|set(line((0,0),3))); ref['T%d'%j]=canon((0,0),0,j,set(beh)|set(coarse((0,0),2))|set(coarse((0,0),5))); ref['W%d'%j]=canon((0,0),0,j,set(beh)|set(coarse((0,0),1))|set(coarse((0,0),5)))
    print('open legs + cut legs',{k:(v[2],v[3]) for k,v in ref.items()}, 'S0=S1=S2',ref['S0'][0]==ref['S1'][0]==ref['S2'][0])
    # (1) which coarse edges does the patch of step t of (O,O1) see at all (common step with the patch, inner or leg)?
    for t in range(3):
        E={e for x in patch((0,0),0,t) for e in steps(x)}; seen=set()
        for x in range(-6,8):
            for y in range(-6,8):
                for d in range(3):
                    if set(coarse((x,y),d))&E: seen.add(((x,y),add((x,y),D[d])))
        bad=[s for s in seen if not ({(0,0),(1,0)}&set(s))]; print('step',t,'coarse edges seen',len(seen),'not ending at O or O1:',bad)
    # (2) every set of cut coarse edges at O (directions 1..5), none at O1 except the possible ones: which windows appear
    names={}
    for k,v in ref.items():
        names.setdefault(v[0],k); names.setdefault(v[1],k+'m')
    cnt={}
    for r in range(1,6):
        for S in itertools.combinations(range(1,6),r):
            for j in range(3):
                M=set(fstep((0,0),0,i) for i in range(j))
                for d in S: M|=set(coarse((0,0),d))
                c=canon((0,0),0,j,M); n=names.get(c[0]) or names.get(c[1]); cnt.setdefault((S,),[]).append(n if n else 'NEW legs %d+%d'%(c[2],c[3]))
    for k,v in cnt.items(): print(k[0],v)
