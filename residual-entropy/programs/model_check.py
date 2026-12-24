#!/usr/bin/env python3
# Method 2, written separately from model_search.py. Input: only a picture (rows from top to bottom). Rebuilds the symbols and
# checks the facts of Section 7 by exhaustive depth-first search. Exit code 1 if a fact fails. usage: python3 model_check.py PICTURE
import sys, resource
from collections import Counter
PIC=open(sys.argv[1]).read().split()
H=len(PIC); W=len(PIC[0]); assert all(len(r)==W for r in PIC)
P=[[PIC[H-1-y][x] for x in range(W)] for y in range(H)]      # P[y][x], y upwards
S4=[(1,0),(0,1),(-1,0),(0,-1)]
def ch(x,y): return P[y%H][x%W]
wires=[(x,y) for y in range(H) for x in range(W) if P[y][x]=='W']
def shape(x,y): return tuple(i for i,(a,b) in enumerate(S4) if ch(x+a,y+b)=='W')
assert all(len(shape(*w))==2 for w in wires)
# connectedness of the wire
seen={wires[0]}; st=[wires[0]]
while st:
    x,y=st.pop()
    for i in shape(x,y):
        q=(x+S4[i][0],y+S4[i][1])
        if q not in seen: seen.add(q); st.append(q)
assert len(seen)==len(wires)
def geo(x,y):
    c=ch(x,y)
    if c=='W': return ('W',shape(x,y))
    t=tuple((i,shape((x+a)%W,(y+b)%H)) for i,(a,b) in enumerate(S4) if ch(x+a,y+b)=='W')
    assert (c=='o')==bool(t), (x,y)
    return ('o',t) if t else ('L',x%W,y%H)
def sym(x,y,bit):
    g=geo(x,y); return (g,((x%W)+(y%H)+bit)%2) if g[0]=='W' else (g,None)
hist=[]
for bit in (0,1):
    c=Counter()
    for y in range(H):
        for x in range(W):
            s=sym(x,y,bit); c[s]+=1
            c['h',s,sym(x+1,y,bit) if x+1<W else sym(0,y,bit)]+=1
            c['v',s,sym(x,y+1,bit) if y+1<H else sym(x,0,bit)]+=1
    hist.append(c)
print('period',W,'x',H,' wire sites',len(wires),' equal single-site and pair counts for both bit values:',hist[0]==hist[1])
F1=hist[0]==hist[1]
if not F1: print('RESULT method 2: FAILED, the two bit values can be told apart by a nearest-neighbour term'); sys.exit(1)
A=sorted({s for c in hist for s in c if len(s)==2},key=repr); print('number of symbols q =',len(A))
hor={(k[1],k[2]) for c in hist for k in c if k[0]=='h'}; ver={(k[1],k[2]) for c in hist for k in c if k[0]=='v'}
# geometry relaxation (bits forgotten)
G=sorted({s[0] for s in A},key=repr); hg={(a[0],b[0]) for a,b in hor}; vg={(a[0],b[0]) for a,b in ver}
R={a:[b for b in G if (a,b) in hg] for a in G}; U={a:[b for b in G if (a,b) in vg] for a in G}
Lf={a:[b for b in G if (b,a) in hg] for a in G}; Dn={a:[b for b in G if (b,a) in vg] for a in G}
NL=[g for g in G if g[0]!='L']
def dirs(g): return (R[g],U[g],Lf[g],Dn[g])
sys.setrecursionlimit(100000)
# (i) every allowed configuration has a label within sup-distance M of every site: exhaustive search for label-free fillings of the (2M+1)-box
def spiral(M):
    return sorted(((x,y) for x in range(-M,M+1) for y in range(-M,M+1)),key=lambda p:(max(abs(p[0]),abs(p[1])),abs(p[0])+abs(p[1]),p))
nodes=0
def labelfree(M,start):
    global nodes
    order=spiral(M); f={(0,0):start}
    def rec(i):
        global nodes
        nodes+=1
        if i==len(order): return True
        x,y=order[i]; cand=None
        for k,(a,b) in enumerate(S4):
            q=(x-a,y-b)
            if q in f:
                c=dirs(f[q])[k]; cand=set(c) if cand is None else cand&set(c)
        for g in cand if cand is not None else NL:
            if g[0]=='L': continue
            f[(x,y)]=g
            if rec(i+1): return True
            del f[(x,y)]
        return False
    return rec(1)
M=next(m for m in range(1,9) if not any(labelfree(m,g) for g in NL)); print('label-free boxes stop at radius M =',M,' nodes',nodes)
# (ii) a label at a site forces the geometry of a whole window: exhaustive count of geometry fillings of the block containing it
def fillings(x0,y0,cap=5):
    # window = block [0,W)x[0,H) plus one site on each side; label (x0,y0) put on its own place
    sites=[(x,y) for x in range(-1,W+1) for y in range(-1,H+1)]
    f={(x0,y0):('L',x0,y0)}; order=[]; seen={(x0,y0)}; fr=[(x0,y0)]
    # order: breadth-first, always the unfilled site with the fewest candidates (dynamic)
    sol=[]
    def cands(p):
        c=None
        for k,(a,b) in enumerate(S4):
            q=(p[0]-a,p[1]-b)
            if q in f:
                s=set(dirs(f[q])[k]); c=s if c is None else c&s
        return c
    S=set(sites)
    def rec():
        if len(sol)>=cap: return
        best=None
        for p in S:
            if p in f: continue
            c=cands(p)
            if c is None: continue
            if best is None or len(c)<len(best[1]): best=(p,c)
            if len(c)<=1: break
        if best is None: sol.append(dict(f)); return
        p,c=best
        for g in c:
            f[p]=g; rec(); del f[p]
    rec(); return sol
bad=0; tested=0
for y in range(H):
    for x in range(W):
        if geo(x,y)[0]!='L': continue
        s=fillings(x,y); tested+=1
        if len(s)!=1 or any(s[0][p]!=geo(*p) for p in s[0]): bad+=1
print('labels tested',tested,' not uniquely forced:',bad)
# (iii) bits: along each wire bond the bits must differ
okb=all(a[1]!=b[1] for a,b in hor|ver if a[0][0]=='W' and b[0][0]=='W'); print('bits differ on every wire bond:',okb)
frame=all(geo(x,y)[0]=='L' for x in range(W) for y in range(H) if x in(0,W-1) or y in (0,H-1)); print('frame of the period carries labels only:',frame)
print('maxrss MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
ok=F1 and M<=2 and bad==0 and okb and frame
print('RESULT method 2:','all facts hold, q = %d'%len(A) if ok else 'FAILED'); sys.exit(not ok)
