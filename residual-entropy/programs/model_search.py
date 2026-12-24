#!/usr/bin/env python3
# Method 1. Finds the period of the 123-state model by a small search, writes its picture to the file given as argument,
# and checks (F1), (F4) and, by arc consistency, (F3) for one label (Section 7 of the paper). usage: python3 model_search.py OUTPUT_PICTURE
# One closed wire (an octagon) per period carries a bit; bits alternate along the wire.
import itertools, sys
from collections import Counter, deque
D={'E':(1,0),'W':(-1,0),'N':(0,1),'S':(0,-1)}
OPP={'E':'W','W':'E','N':'S','S':'N'}
def loop(corners):
    pts=[]
    m=len(corners)
    for a in range(m):
        (x0,y0),(x1,y1)=corners[a],corners[(a+1)%m]
        dx=(x1>x0)-(x1<x0); dy=(y1>y0)-(y1<y0); assert dx==0 or dy==0
        x,y=x0,y0
        while (x,y)!=(x1,y1): pts.append((x,y)); x+=dx; y+=dy
    assert len(set(pts))==len(pts); return pts
def wiretypes(pts):
    s=set(pts); T={}
    m=len(pts)
    for a,p in enumerate(pts):
        nb=set()
        for q in (pts[a-1],pts[(a+1)%m]):
            for k,(dx,dy) in D.items():
                if (p[0]+dx,p[1]+dy)==q: nb.add(k)
        # the wire must not touch itself
        real={k for k,(dx,dy) in D.items() if (p[0]+dx,p[1]+dy) in s}
        if real!=nb or len(nb)!=2: return None
        T[p]=''.join(sorted(nb))
    return T
def block(corners,L1,L2,c):
    T=wiretypes(loop(corners))
    if T is None: return None
    B={}
    for x in range(L1):
        for y in range(L2):
            p=(x,y)
            if p in T: B[p]=('wire',T[p],(x+y+c)%2); continue
            adj=tuple(sorted((k,T[(x+dx,y+dy)]) for k,(dx,dy) in D.items() if (x+dx,y+dy) in T))
            B[p]=('near',adj) if adj else ('lab',x,y)
    return B
def counts(B,L1,L2):
    C=Counter()
    for (x,y),s in B.items():
        C[('1',s)]+=1
        C[('E',s,B[((x+1)%L1,y)])]+=1
        C[('N',s,B[(x,(y+1)%L2)])]+=1
    return C
def search():
    # octagon of "T" form: base bar 0..a x 0..., bump e..c up to height d; every un-oriented corner type occurs exactly twice
    best=None
    for a in range(10,17):
      for b in range(4,8):
        for b2 in range(4,8):
          for d in range(max(b,b2)+3,max(b,b2)+7):
            for e in range(3,a-5):
              for c in range(e+4,a-2):
                cor=[(0,0),(a,0),(a,b),(c,b),(c,d),(e,d),(e,b2),(0,b2)]
                area=(a+5)*(d+5)
                if best and area>=best[0]: continue
                T=wiretypes(loop(cor))
                if T is None: continue
                cor2=[(x+2,y+2) for x,y in cor]; L1,L2=a+5,d+5
                B0,B1=(block(cor2,L1,L2,k) for k in (0,1))
                if counts(B0,L1,L2)==counts(B1,L1,L2): best=(area,cor2,L1,L2)
    return best
def verify(cor,L1,L2):
    B=[block(cor,L1,L2,k) for k in (0,1)]
    C=[counts(b,L1,L2) for b in B]
    out={'balanced':C[0]==C[1]}
    allowed={'E':set(),'N':set()}
    for c in C:
        for k in c:
            if k[0] in 'EN' and len(k)==3: allowed[k[0]].add((k[1],k[2]))
    syms=sorted({s for b in B for s in b.values()},key=str); out['q']=len(syms)
    nxt={k:{s:set() for s in syms} for k in D}
    for a,b in allowed['E']: nxt['E'][a].add(b); nxt['W'][b].add(a)
    for a,b in allowed['N']: nxt['N'][a].add(b); nxt['S'][b].add(a)
    labs=[s for s in syms if s[0]=='lab']
    cnt=Counter(s for s in B[0].values() if s[0]=='lab'); out['labels_unique']=max(cnt.values())==1
    # (i) from every symbol a forced path of at most 4 steps reaches a label: choose best direction repeatedly
    dist={s:0 for s in labs}
    for step in range(1,8):
        for s in syms:
            if s in dist: continue
            for k in D:
                if nxt[k][s] and all(t in dist and dist[t]<step for t in nxt[k][s]): dist[s]=step; break
    out['max_steps_to_label']=max(dist.get(s,99) for s in syms)
    # (ii) arc consistency on a (2 L1+1)x(2 L2+1) window with one label fixed in the centre: domains must shrink to the block pattern up to the bit
    W1,W2=2*L1+1,2*L2+1
    base=(0,0)
    dom={(x,y):set(syms) for x in range(-L1,L1+1) for y in range(-L2,L2+1)}
    dom[(0,0)]={B[0][base]}; assert B[0][base][0]=='lab'
    Q=deque([(0,0)])
    while Q:
        p=Q.popleft()
        for k,(dx,dy) in D.items():
            q=(p[0]+dx,p[1]+dy)
            if q not in dom: continue
            sup=set().union(*(nxt[k][s] for s in dom[p])) if dom[p] else set()
            new=dom[q]&sup
            if new!=dom[q]: dom[q]=new; Q.append(q)
    ok=True; free=0
    for (x,y),S in dom.items():
        p=(x%L1,y%L2); target={B[0][p],B[1][p]}
        interior=-L1<x<L1 and -L2<y<L2
        if not S<=target or not S:
            if interior: ok=False
        if len(S)==2: free+=1
    out['forced_up_to_bits_interior']=ok; out['free_sites_window']=free
    # bits along the wire alternate: one free bit per loop
    P=loop(cor); out['wire_length']=len(P); m=len(P); alt=True
    for a in range(m):
        p,q=P[a],P[(a+1)%m]
        k=[k for k,(dx,dy) in D.items() if (p[0]+dx,p[1]+dy)==q][0]
        for bb in (0,1):
            s=B[bb][p]; 
            tgt={B[0][q],B[1][q]}
            if len(nxt[k][s]&tgt)!=1: alt=False
    out['bit_propagates']=alt
    # frame (outer boundary of the block) consists of unique labels
    out['frame_labels']=all(B[0][(x,y)][0]=='lab' for x in range(L1) for y in range(L2) if x in(0,L1-1) or y in (0,L2-1))
    return out,B
if __name__=='__main__':
    b=search(); print('best',b)
    if b:
        out,B=verify(*b[1:]); print(out)
        area,cor,L1,L2=b
        pic=[''.join('%d'%B[0][(x,y)][2] if B[0][(x,y)][0]=='wire' else ('o' if B[0][(x,y)][0]=='near' else '.') for x in range(L1)) for y in range(L2-1,-1,-1)]
        assert out['balanced'] and out['q']==123 and out['forced_up_to_bits_interior'] and out['bit_propagates'] and out['frame_labels'] and out['labels_unique']
        print('RESULT method 1: all facts hold, q =',out['q'],'wire',out['wire_length'],'period',L1,'x',L2)
        print('\n'.join(pic)); open(sys.argv[1],'w').write('\n'.join(r.replace('0','W').replace('1','W') for r in pic)+'\n')
