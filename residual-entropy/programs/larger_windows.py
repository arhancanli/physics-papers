#!/usr/bin/env python3
# TEST, not a proof (Section 7.4 of the paper). Are there longer loops for which ALL windows of (R+1) x (R+1) sites occur equally
# often in the two patterns? The forcing of the period is tested from a sample of labels only. usage: python3 larger_windows.py 1 2 3
# Symbols: wire site = wire pattern in the window of radius R around it + bit; site at sup-distance <= R from the wire = that pattern; else unique label.
import sys,resource,itertools
from collections import Counter,deque
def loop(cor):
    P=[]
    for (x0,y0),(x1,y1) in zip(cor,cor[1:]+cor[:1]):
        dx=(x1>x0)-(x1<x0);dy=(y1>y0)-(y1<y0);x,y=x0,y0
        while (x,y)!=(x1,y1): P.append((x,y));x+=dx;y+=dy
    return P
def model(R,par):
    s=4*R+2; a,b,c,d,e,b2=(m*s+p for m,p in zip((3,1,2,2,1,1),par)); m=R+1
    cor=[(x+m,y+m) for x,y in [(0,0),(a,0),(a,b),(c,b),(c,d),(e,d),(e,b2),(0,b2)]]
    P=loop(cor); assert len(set(P))==len(P); w=set(P); L1=a+2*m+1; L2=d+2*m+1
    win=[(i,j) for i in range(-R,R+1) for j in range(-R,R+1)]
    g={}
    for x in range(L1):
        for y in range(L2):
            t=frozenset(o for o in win if (x+o[0],y+o[1]) in w)
            g[x,y]=('w',t) if (x,y) in w else ('n',t) if t else ('b',x,y)
    # integer names
    N={}; f=lambda s:N.setdefault(s,len(N))
    B=[{p:f((s,(p[0]+p[1]+k)&1) if s[0]=='w' else s) for p,s in g.items()} for k in (0,1)]
    return L1,L2,P,g,B,N
def windows(B,L1,L2,n):
    o=[(i,j) for i in range(n) for j in range(n)]
    return Counter(tuple(B[(x+i)%L1,(y+j)%L2] for i,j in o) for x in range(L1) for y in range(L2))
def forced(L1,L2,g,B,N):
    q=len(N); lab={N[s] for s in N if s[0]=='b'}; D=[(1,0),(-1,0),(0,1),(0,-1)]
    nx=[[set() for _ in range(q)] for _ in D]
    for b in B:
        for (x,y),s in b.items():
            for k,(i,j) in enumerate(D): nx[k][s].add(b[(x+i)%L1,(y+j)%L2])
    dist={s:0 for s in lab}
    for st in range(1,60):
        for s in range(q):
            if s not in dist and any(all(dist.get(t,99)<st for t in nx[k][s]) for k in range(4)): dist[s]=st
    mx=max(dist.get(s,99) for s in range(q)); bad=0; tested=0
    sites=[(x,y) for x in range(-1,L1+1) for y in range(-1,L2+1)]
    labs=[p for p in g if g[p][0]=='b']
    for p0 in labs[::max(1,len(labs)//40)]+[labs[-1]]:   # sample of start labels
        dom={p0:{B[0][p0]}}; Q=deque([p0]); S=set(sites); tested+=1
        while Q:
            p=Q.popleft()
            for k,(i,j) in enumerate(D):
                r=(p[0]+i,p[1]+j)
                if r not in S: continue
                sup=set().union(*(nx[k][s] for s in dom[p])); new=sup&dom[r] if r in dom else sup
                if new!=dom.get(r): dom[r]=new; Q.append(r)
        bad+=any(dom[x,y]!={B[0][x%L1,y%L2],B[1][x%L1,y%L2]} for x,y in sites)
    return mx,tested,bad
for R in map(int,sys.argv[1:]):
    ok=None
    for par in itertools.product(range(2),repeat=6):
        L1,L2,P,g,B,N=model(R,par)
        if len(P)%2: continue
        if windows(B[0],L1,L2,R+1)==windows(B[1],L1,L2,R+1): 
            if ok is None or L1*L2<ok[0]: ok=(L1*L2,par)
    if ok is None: print('R',R,'no balanced loop in the small family'); continue
    L1,L2,P,g,B,N=model(R,ok[1])
    print('R',R,'period',L1,L2,'q',len(N),'loop',len(P),'all (R+1)-windows equally often: True; (R+2)-windows:',windows(B[0],L1,L2,R+2)==windows(B[1],L1,L2,R+2),
          ' [max steps to a label, start labels tested, not forced] =',forced(L1,L2,g,B,N),flush=True)
print('RESULT maxrss MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
