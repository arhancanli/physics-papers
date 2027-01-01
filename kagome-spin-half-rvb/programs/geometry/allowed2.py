"""allowed2.py : Lemma 6.1 (iv), all lists with controls; second program, with separate geometry: triangles = 3*centroid, steps = 2*midpoint; exact integers."""
U=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
def ad(p,d,k=1): d%=6; return (p[0]+k*U[d][0],p[1]+k*U[d][1])
def rot(v,k):
    for _ in range(k%6): v=(-v[1],v[0]+v[1])
    return v
PT=[(x,0) for x in range(-1,3)]+[(x,1) for x in range(-2,3)]+[(x,2) for x in range(-2,2)]+[(x,-1) for x in range(-1,4)]+[(x,-2) for x in range(0,4)]
def tris(p): return [(3*p[0]+a,3*p[1]+b) for a,b in ((1,1),(-2,1),(1,-2),(-1,2),(2,-1),(-1,-1))]
def sides(T):
    if T[0]%3==1: q=((T[0]-1)//3,(T[1]-1)//3); o=((1,0),(0,1),(1,1))
    else: q=((T[0]-2)//3,(T[1]-2)//3); o=((1,1),(1,2),(2,1))
    return [(2*q[0]+a,2*q[1]+b) for a,b in o]
def st(c,d): d%=6; return (2*c[0]+U[d][0],2*c[1]+U[d][1])
def steps(O,d,n=3): return [st(ad((3*O[0],3*O[1]),d,i),d) for i in range(n)]
_P={};_W={}
def patch(O,d,t):
    k=(O,d%6,t)
    if k not in _P:
        c=ad((3*O[0],3*O[1]),d,t);S=set()
        for q in PT:
            r=rot(q,d);S.update(tris((c[0]+r[0],c[1]+r[1])))
        nb={}
        for T in S:
            for s in sides(T): nb.setdefault(s,[]).append(T)
        assert len(S)==62 and len(nb[st(c,d)])==2
        _P[k]=(nb,frozenset(nb),st(c,d))
    return _P[k]
def window(O,d,t,M):
    """cell of step t of the coarse edge (O,d); its steps 0..t-1 are cut; M = cut steps"""
    nb,E,w=patch(O,d,t);cut=(M&E)|frozenset(s for s in steps(O,d,t) if s in E);cut=cut-{w};k=(O,d%6,t,cut)
    if k not in _W:
        if len(_W)>40000: _W.clear()
        got=set(nb[w]);todo=list(got)
        while todo:
            T=todo.pop()
            for s in sides(T):
                if s not in cut:
                    for V in nb[s]:
                        if V not in got: got.add(V);todo.append(V)
        _W[k]=(frozenset(got),frozenset(s for T in got for s in sides(T) if s not in cut))
    return _W[k]
def clash(O,d,M,L):
    """does a window of the coarse edge (O,d) share a triangle or an open step with the lost cell L?"""
    for t in range(3):
        w=window(O,d,t,M)
        if not w[0].isdisjoint(L[0]) or not w[1].isdisjoint(L[1]): return True
    return False
A=(-3,-2,-2);B=(3,3,4)
def dead(p,j): x,y=p; return A[j]<x<B[j] and A[j]<x+y<B[j] and -3<y<3


none=frozenset()
def lost(j,M=none): return window((0,0),0,j,frozenset(M))
R=range(-7,9);E=[((x,y),d) for x in R for y in R for d in range(6)]
for j in range(3):
    L=lost(j);bad=[(X,d) for X,d in E if X!=(0,0) and ad(X,d)!=(0,0) and clash(X,d,none,L)]
    print('Z',j,'size',sum(dead((x,y),j) for x in R for y in R),'clashing edges',len(bad),'with both ends outside Z',sum(not dead(X,j) and not dead(ad(X,d),j) for X,d in bad))
def cuts(m,line,ext):
    M=set();N={(-t,0) for t in range(m+1)}|{(1,0)}
    for t in range(1,m+1): M.update(steps((-t,0),0))
    if line is not None:
        S0=(-m,0)
        for t in(-1,0): M.update(steps(ad(S0,line,t),line));N|={ad(S0,line,t),ad(S0,line,t+1)}
    for o,d in ext: M.update(steps(o,d));N|={o,ad(o,d)}
    return frozenset(M),N
def test(name,ms,lines,ext,reg,js=(0,1,2)):
    n=b=0;ex=None
    for m in ms:
        for line in lines:
            M,N=cuts(m,line,ext(m))
            for j in js:
                L=lost(j,M)
                for X,d in E:
                    Y=ad(X,d)
                    if X in N or Y in N or not(dead(X,j) or dead(Y,j)): continue
                    if not any(f(X) and f(Y) for f in reg(m,line)): continue
                    n+=1
                    if clash(X,d,M,L): b+=1;ex=ex or(m,line,j,X,d)
    print(name,'edges at dead nodes',n,'clash',b,ex or '')
def Y(m,line): return [lambda p:p[0]<=-1-m,lambda p:p[0]+p[1]<=-2-m] if line==1 else [lambda p:p[0]+p[1]<=-1-m,lambda p:p[0]<=-2-m]
up=lambda m,l:[lambda p:p[1]>=2]; dg=lambda m,l:[lambda p:p[0]+p[1]>=3]
roof=lambda a:(lambda m:[((x,1),3) for x in range(-min(m,2),a+1)]); diag=lambda m:[((x,2-x),2) for x in range(3,0,-1)]
test("(iv)(a)",range(5),(1,5),lambda m:[],Y)
test("(iv)(b)",range(5),(1,5),roof(2),up)
test("l_0=0: y>=2, roof only to (1,1)",range(1,5),(1,5),roof(1),up)
test("l_0=0: y>=2, roof to (2,1)",range(1,5),(1,5),roof(2),up)
test("l_0=0: x+y>=3, C on x+y=2 from (3,-1) to (0,2)",range(1,5),(1,5),diag,dg)
test("control: x+y>=3, no C there",range(1,5),(1,5),lambda m:[],dg)
test("control: y>=2, no roof",range(1,5),(1,5),lambda m:[],up)

test("one edge (2,0)-(1,1), x+y>=3, l_0=0",range(1,5),(1,5),lambda m:[((2,0),2)],dg)
test("control: only (3,-1)-(2,0) and (1,1)-(0,2)",range(1,5),(1,5),lambda m:[((3,-1),2),((1,1),2)],dg)
test("m=0, y>=2, roof to (1,1)",(0,),(1,5),roof(1),up)
for a,mm in ((2,(3,)),(1,(3,))): test("m=3 without the older line, y>=2, roof to (%d,1)"%a,mm,(None,),roof(a),up)
test("m=3 without the older line, one edge (2,0)-(1,1), x+y>=3",(3,),(None,),lambda m:[((2,0),2)],dg)
