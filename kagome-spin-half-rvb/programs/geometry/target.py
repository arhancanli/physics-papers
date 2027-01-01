"""target.py [PICTURES] : the condition "every node of C stays at least eight coarse steps before the target line" (Lemma 8.1, Section 9 (f)). Integers, random pictures, no proof: it can only refute.
C = random simple path from the rim to y, F = random plan from y: right corners only, last ray of direction g = 5 (down), target line horizontal. Height of (x,y) = y. Tested, for every plan that is simple and does not meet C:
 (i) the last corner is not lower than y;  (ii) no node before the last corner is lower than the lowest node of C;
 (iii) put the target line eight steps below C and below the place where the last ray ends on K': then every node that a later walk can reach (left of C and F, before K') is at least eight steps before it.
Controls: (ii) without C (any simple plan) must be violated: a plan can dip and wind round; (iii) with a line that looks at the place on K' only must be violated."""
import sys,random,heapq
U=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]; R=16; P=int(sys.argv[1]) if len(sys.argv)>1 else 6000; rnd=random.Random(5)
add=lambda p,d,n=1:(p[0]+n*U[d%6][0],p[1]+n*U[d%6][1]); inside=lambda p:max(abs(p[0]),abs(p[1]),abs(p[0]+p[1]))<=R
def plan(y):
    J=rnd.randint(1,9); d=5+J-1; N=[y]; cor=None; p=y
    for a in range(J):
        n=rnd.randint(1 if a==0 else 2,rnd.choice((2,3,5,8))) if a<J-1 else 0
        if a==J-1:
            cor=len(N)-1
            while inside(add(p,d)): p=add(p,d); N.append(p)
        for _ in range(n):
            p=add(p,d); N.append(p)
            if not inside(p): return None
        d-=1
    return (N,cor) if len(set(N))==len(N) else None
def chain(y,block,low):          # random simple path from y to the rim that avoids block; low: weight of low nodes
    D={y:0}; pre={y:None}; Q=[(0,y)]
    while Q:
        d,p=heapq.heappop(Q)
        if d>D[p]: continue
        if max(abs(p[0]),abs(p[1]),abs(p[0]+p[1]))==R and p[1]>-R:    # the rim, but not the target side
            C=[]
            while p is not None: C.append(p); p=pre[p]
            return C
        for k in range(6):
            q=add(p,k)
            if inside(q) and q not in block:
                e=d+rnd.random()+(low if q[1]<y[1] else 0)
                if e<D.get(q,1e9): D[q]=e; pre[q]=p; heapq.heappush(Q,(e,q))
    return None
n=[0]*4; bad=[0]*4; wind=0; ctl=0; ctl3=0; n3=0
for _ in range(P):
    y=(rnd.randint(-4,4),rnd.randint(-2,6)); f=plan(y)
    if not f: continue
    N,c=f; hN=min(q[1] for q in N[:c+1]); ctl+=hN<y[1]; C=chain(y,set(N[1:]),rnd.choice((0,.5,6)))
    if not C: continue
    n[1]+=1; hC=min(q[1] for q in C); bad[0]+=N[c][1]<y[1]; bad[1]+=hN<hC; wind+=hN<y[1]
    # (iii) K' = the column to the right: a line of direction 1 or 2 upwards through a node b of the last ray; everything on its left, left of C and F, is where later nodes can lie
    if c+3>=len(N): continue
    b=N[rnd.randint(c+2,min(len(N)-1,c+9))]; ib=N.index(b); K=[b]; p=b; ok=True
    while inside(add(p,1)): p=add(p,rnd.choice((1,2))); K.append(p); ok&=p not in C and p not in N
    if not ok or not inside(K[-1]): continue
    wall=set(C)|set(N[:ib+1])|set(K); st=[]
    for i in range(1,ib):                       # nodes on the left side of F
        a,m,e=N[i-1],N[i],N[i+1]; di=[k for k in range(6) if add(a,k)==m][0]; do=[k for k in range(6) if add(m,k)==e][0]; k=do+1
        while k%6!=(di+3)%6: q=add(m,k); st+= [q] if q not in wall and inside(q) else []; k+=1
    seen=set(st); leak=False
    while st:
        p=st.pop()
        for k in range(6):
            q=add(p,k)
            if not inside(q): continue
            if q not in wall and q not in seen: seen.add(q); st.append(q)
    # the region is cut off below only if the rim part between C and K' lies above: take the pictures in which it does not reach the target side
    if not seen or any(q[1]==-R for q in seen): continue
    n3+=1; line=min(hC,b[1])-8; bad[2]+=min(q[1] for q in seen)-line<8; ctl3+=min(q[1] for q in seen)<b[1]
print('RESULT target: pictures %d (plans that go below their start before the last corner: %d), (i) violated %d, (ii) violated %d; (iii) %d pictures with K\', violated %d | controls: plans without C below their start %d, line below the place on K\' only: too high in %d'%(n[1],wind,bad[0],bad[1],n3,bad[2],ctl,ctl3), 'PASS' if not any(bad[:3]) and ctl and ctl3 and wind and n3>50 else 'FAIL')
