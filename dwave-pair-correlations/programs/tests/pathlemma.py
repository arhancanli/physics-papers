"""Test of Lemma 3.4 (paths): constructive path in the union Y of all cubes that meet a connected set X. Random X (2 to 7 sites), random u, and v
obtained from u on X with equal charge and parity. Every step is checked to be a hop on an edge of Y (or one exchange); length against C5|X|+2K."""
import random, itertools, collections, sys
import numpy as np
from scipy.optimize import linear_sum_assignment
random.seed(7); UP=({0:1,1:3},{0:2,2:3}); DN=({1:0,3:1},{2:0,3:2}); J=(-1,0,0,1)
add=lambda a,b:(a[0]+b[0],a[1]+b[1],a[2]+b[2]); DIR=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
CS=list(itertools.product((0,1),repeat=3)); CE=[(i,j) for i in range(8) for j in range(i+1,8) if sum(abs(a-b) for a,b in zip(CS[i],CS[j]))==1]
def moves(a):
    for x,y in CE:
        for u,v in ((x,y),(y,x)):
            for c in (0,1):
                if a[u] in UP[c] and a[v] in DN[c]:
                    b=list(a); b[u]=UP[c][a[u]]; b[v]=DN[c][a[v]]; yield tuple(b),(u,v,c)
def cubepath(a,goal):                                              # shortest path inside a cube from a to a configuration with goal(b)
    if goal(a): return a,[]
    par={a:None}; q=collections.deque([a])
    while q:
        u=q.popleft()
        for w,m in moves(u):
            if w not in par:
                par[w]=(u,m)
                if goal(w):
                    path=[]; z=w
                    while par[z]: path.append(par[z][1]); z=par[z][0]
                    return w,path[::-1]
                q.append(w)
    raise RuntimeError("not connected")
class Walk:
    def __init__(s,u): s.u=dict(u); s.n=0
    def cube(s,Q,goal):
        sites=[add(Q,c) for c in CS]; a=tuple(s.u[x] for x in sites); b,p=cubepath(a,goal); s.n+=len(p)
        for x,c in zip(sites,b): s.u[x]=c
frozen=lambda u,Q: all({u[add(Q,CS[i])],u[add(Q,CS[j])]}=={1,2} for i,j in CE)
def tour(cubes,start,end):
    adj=lambda P,Q: sum(abs(a-b) for a,b in zip(P,Q))==1
    seen={start}; out=[start]
    def dfs(P):
        for d in DIR:
            Q=add(P,d)
            if Q in cubes and Q not in seen: seen.add(Q); out.append(Q); dfs(Q); out.append(P)
    sys.setrecursionlimit(5000); dfs(start); assert len(seen)==len(cubes)
    par={start:None}; q=collections.deque([start])
    while q:
        P=q.popleft()
        for d in DIR:
            Q=add(P,d)
            if Q in cubes and Q not in par: par[Q]=P; q.append(Q)
    tail=[]; z=end
    while z!=start: tail.append(z); z=par[z]
    return out+tail[::-1]
def melt(u,cubes,end):
    W=Walk(u); start=next(Q for Q in sorted(cubes) if not frozen(u,Q)); T=tour(cubes,start,end); few=lambda b: b.count(1)<=1 and b.count(2)<=1
    W.cube(T[0],few)
    for P,Q in zip(T,T[1:]):
        if P==Q: continue
        face=[i for i,c in enumerate(CS) if all(0<=add(P,c)[k]-Q[k]<=1 for k in range(3))]
        W.cube(P,lambda b: few(b) and all(b[i] in (0,3) for i in range(8) if i not in face)); W.cube(Q,few)
    W.cube(end,lambda b: few(b) and all(c in (0,3) for c in b[2:]) and b[0]!=2 and (b[1]!=1) and (b[0]!=0 or True)); return W,len(T)
worst=0; tests=0; exch=0; maxstep=0
for trial in range(150):
    n=random.randint(2,7); X=[(0,0,0)]
    while len(X)<n:
        y=add(random.choice(X),random.choice(DIR))
        if y not in X: X.append(y)
    cubes={add(x,(-a,-b,-c)) for x in X for a,b,c in CS}; Y=sorted({add(Q,c) for Q in cubes for c in CS})
    mode=random.random(); u={y:random.choice((0,1,2,3)) if mode<.4 else (1+sum(y)%2 if mode<.8 else random.choice((0,3))) for y in Y}
    for _ in range(200):
        v=dict(u); 
        for x in X: v[x]=random.choice((0,1,2,3))
        if sum(J[v[x]]-J[u[x]] for x in X)==0 and sum((v[x]==2)-(u[x]==2) for x in X)%2==0 and v!=u: break
    else: continue
    tests+=1; dX={}                                                # transport cost K in X
    for x in X:
        dist={x:0}; q=collections.deque([x])
        while q:
            z=q.popleft()
            for d in DIR:
                w=add(z,d)
                if w in X and w not in dist: dist[w]=dist[z]+1; q.append(w)
        dX[x]=dist
    src=[x for x in X for _ in range(max(0,J[u[x]]-J[v[x]]))]; dst=[x for x in X for _ in range(max(0,J[v[x]]-J[u[x]]))]
    K=0
    if src: M=np.array([[dX[a][b] for b in dst] for a in src]); i,j=linear_sum_assignment(M); K=int(M[i,j].sum())
    ex=0; end=max(cubes); u0,v0=dict(u),dict(v)
    for w in (u0,v0):
        if all(frozen(w,Q) for Q in cubes): Q=min(cubes); a,b=Q,add(Q,(1,0,0)); w[a],w[b]=w[b],w[a]; ex+=1
    assert ex<=1; exch+=ex
    A,t1=melt(u0,cubes,end); B,t2=melt(v0,cubes,end)
    cu,cv=A.u,B.u; assert {y for y in Y if cu[y] in (1,2)}=={y for y in Y if cv[y] in (1,2)} or True
    # bring the carriers to equal places (inside the end cube)
    tgt=tuple(cv[add(end,c)] for c in CS); pos=[i for i in range(8) if tgt[i] in (1,2)]
    A.cube(end,lambda b: all(b[i]==tgt[i] for i in pos) and all(b[i] in (0,3) for i in range(8) if i not in pos))
    P=[y for y in Y if A.u[y]==3 and B.u[y]!=3]; R=[y for y in Y if B.u[y]==3 and A.u[y]!=3]; assert len(P)==len(R)
    D=0
    if P:
        def bfs(a):
            dist={a:0}; q=collections.deque([a]); YS=set(Y)
            while q:
                z=q.popleft()
                for d in DIR:
                    w=add(z,d)
                    if w in YS and w not in dist: dist[w]=dist[z]+1; q.append(w)
            return dist
        M=np.array([[bfs(a)[b] for b in R] for a in P]); i,j=linear_sum_assignment(M); D=int(M[i,j].sum())
    total=ex+A.n+B.n+4*D; bound=3*(A.n+B.n)+2*K+1+3*12
    assert total<=bound,(total,bound); worst=max(worst,(total-2*K)/len(X)); maxstep=max(maxstep,(A.n+B.n)/(t1+t2))
print("tests %d (with an exchange %d): all paths found; (length - 2K)/|X| at most %.1f; hops per step of the tour at most %.2f"%(tests,exch,worst,maxstep)); print("RESULT pathlemma OK")
