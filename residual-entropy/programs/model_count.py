#!/usr/bin/env python3
# Method 3, written separately from the other two programs. Input: only a picture. usage: python3 model_count.py PICTURE
# Method: exact COUNTING of fillings, site by site (broken-profile transfer, integers), on the level of the full 123 symbols;
# no arc consistency, no "geometry without bits" relaxation.
import sys,resource
FAIL=[]
def need(name,x):
    if not x: FAIL.append(name)
from collections import Counter,defaultdict
rows=open(sys.argv[1]).read().split(); rows=rows[::-1]; H=len(rows); W=len(rows[0])
at=lambda x,y: rows[y%H][x%W]
NB=dict(R=(1,0),U=(0,1),L=(-1,0),D=(0,-1))
arms=lambda x,y: ''.join(k for k in 'RULD' if at(x+NB[k][0],y+NB[k][1])=='W')
def sym(x,y,c):
    x%=W;y%=H;ch=at(x,y)
    if ch=='W': return 'w%s%d'%(arms(x,y),(x+y+c)&1)
    if ch=='o': return 'n'+','.join(k+arms(x+NB[k][0],y+NB[k][1]) for k in 'RULD' if at(x+NB[k][0],y+NB[k][1])=='W')
    return 'b%d.%d'%(x,y)
def offs(dx,dy,c): return Counter((sym(x,y,c),sym(x+dx,y+dy,c)) for x in range(W) for y in range(H))
one=[Counter(sym(x,y,c) for x in range(W) for y in range(H)) for c in (0,1)]
print('period',W,H,'symbols',len(set(one[0])|set(one[1])),'labels',sum(s[0]=='b' for s in one[0]),'wire sites',sum(r.count('W') for r in rows))
print('F1 sites',one[0]==one[1],' horizontal pairs',offs(1,0,0)==offs(1,0,1),' vertical pairs',offs(0,1,0)==offs(0,1,1))
need('F1',one[0]==one[1] and offs(1,0,0)==offs(1,0,1) and offs(0,1,0)==offs(0,1,1))
if FAIL: print('RESULT method 3: FAILED',FAIL); sys.exit(1)
# which pair distances DO see the difference of the two bit patterns?
see=[(dx,dy) for dx in range(-3,4) for dy in range(0,4) if (dy>0 or dx>0) and offs(dx,dy,0)!=offs(dx,dy,1)]
print('pair offsets (|dx|,dy<=3) that distinguish the two patterns:',see)
tri=lambda c:Counter((sym(x,y,c),sym(x+1,y,c),sym(x,y+1,c),sym(x+1,y+1,c)) for x in range(W) for y in range(H))
print('2x2 plaquette terms distinguish them:',tri(0)!=tri(1))
A=sorted(set(one[0])|set(one[1])); I={s:i for i,s in enumerate(A)}; q=len(A)
hz={(I[a],I[b]) for c in (0,1) for a,b in offs(1,0,c)}; vt={(I[a],I[b]) for c in (0,1) for a,b in offs(0,1,c)}
right=[{b for a,b in hz if a==i} for i in range(q)]; up=[{b for a,b in vt if a==i} for i in range(q)]
down=[{a for a,b in vt if b==i} for i in range(q)]
lab={i for i in range(q) if A[i][0]=='b'}
print('allowed horizontal, vertical pairs',len(hz),len(vt))
# (F4)
print('F4 frame only labels',all(at(x,y)=='.' for x in range(W) for y in range(H) if x in (0,W-1) or y in (0,H-1)),
      ' every label once',all(one[0][A[i]]==1 for i in lab))
need('F4',all(at(x,y)=='.' for x in range(W) for y in range(H) if x in (0,W-1) or y in (0,H-1)) and all(one[0][A[i]]==1 for i in lab))
peak=0
def words(n,first,pred=None):   # horizontal words of length n
    L=[(a,) for a in first(0)]
    for k in range(1,n): L=[w+(b,) for w in L for b in right[w[-1]] if b in first(k)]
    return L
def step(P,vert,first,cyc=False):   # P: dict row->count ; returns dict of rows above (vert=up) or below (vert=down)
    global peak
    n=len(next(iter(P))) if P else 0
    T=defaultdict(int)
    for w,m in P.items():
        part=[()]
        for k in range(n):
            part=[p+(b,) for p in part for b in vert[w[k]] if b in first(k) and (not p or b in right[p[-1]])]
            if not part: break
        for p in part:
            if cyc and p[0] not in right[p[-1]]: continue
            T[p]+=m
    peak=max(peak,len(T)); return T
allq=set(range(q)); nol=allq-lab
# (F2): number of label-free m x m boxes
for m in range(1,7):
    P={w:1 for w in words(m,lambda k:nol)}
    for _ in range(m-1):
        P=step(P,up,lambda k:nol)
        if not P: break
    print('F2 label-free %dx%d boxes: %d'%(m,m,sum(P.values())))
    if not P: break
need('F2',not P and m<=5)
# (F3): fillings of the window [-1,W]x[-1,H] with label (i,j) at place (i,j): rows upward and downward from row j, on the level of all symbols
res=Counter(); wrong=0
target=[[{sym(x,y,0),sym(x,y,1)} for x in range(-1,W+1)] for y in range(-1,H+1)]
for i0 in sorted(lab):
    i,j=map(int,A[i0][1:].split('.'))
    row=words(W+2,lambda k:{i0} if k==i+1 else allq)
    # count pairs (upper part, lower part) row by row; keep the row word of row j as index
    tot=0
    for w in row:
        Pu={w:1}
        for y in range(j+1,H+1):
            Pu=step(Pu,up,lambda k:allq)
            if not Pu: break
        if not Pu: continue
        Pd={w:1}
        for y in range(j-1,-2,-1):
            Pd=step(Pd,down,lambda k:allq)
            if not Pd: break
        if not Pd: continue
        tot+=sum(Pu.values())*sum(Pd.values())
        if any(A[w[k]] not in target[j+1][k] for k in range(W+2)): wrong+=1
        if any(A[r[k]] not in target[H+1][k] for r in Pu for k in range(W+2)) or any(A[r[k]] not in target[0][k] for r in Pd for k in range(W+2)): wrong+=1
    res[tot]+=1
need('F3',set(res)=={2} and not wrong and sum(res.values())==len(lab))
print('F3 number of fillings of the window : number of labels =',dict(res),' rows off target',wrong)
# whole tori: number of allowed configurations of the N x M torus; prediction 195*2^(ab) for N=15a, M=13b, else 0
def torus(N,M,rowsN):
    t=0
    for w0 in rowsN:
        P={w0:1}
        for _ in range(M-1):
            P=step(P,up,lambda k:allq,True)
            if not P: break
        for w,m in P.items():
            if all(w0[k] in up[w[k]] for k in range(N)): t+=m
    return t
def cyc(N,cap=400000):
    L=[(a,) for a in range(q)]
    for k in range(1,N):
        L=[w+(b,) for w in L for b in right[w[-1]]]
        if len(L)>cap: return None
    return [w for w in L if w[0] in right[w[-1]]]
for N,M in ((15,13),(15,26),(15,12),(15,14),(14,13),(13,13),(12,13),(10,10),(8,8)):
    C=cyc(N)
    if C is None: print('torus',N,M,'too many rows, skipped'); continue
    a=N/15;b=M/13; pred=195*2**int(a*b) if a==int(a) and b==int(b) else 0
    z=torus(N,M,C); print('torus %dx%d: rows %d, configurations %d, predicted %d %s'%(N,M,len(C),z,pred,'OK' if z==pred else 'BAD')); need('torus',z==pred)
    if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>6e8: print('memory limit'); break
print('RESULT method 3:','all facts hold, q = %d'%q if not FAIL else 'FAILED %s'%FAIL,'; peak rows',peak,' maxrss MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
sys.exit(bool(FAIL))
