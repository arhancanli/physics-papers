"""(C3): the form of a cell with w open is positive on ALL labels, for every window the start, the crossing of K and the closing can meet. Exact.
Ear = path of m triangles, each joined to the next, both ends closed by omega (a cut leg, or an open edge to a piece whose form is already >= c > 0:
the bond form sum_s |g_s><g_s| against the identity gives 2|0><0| + sum_s |s><s| on the other side, again an omega with positive weights). LEMMA A: the ear is positive on its 3^m labels:
rank 3^m of the integer matrix V (labels -> spins and omega legs), modulo a prime. LEMMA B: every cell that occurs is built up by ears (search). usage: ears.py"""
import sys,os,itertools; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from geo import *
p=2147483629
def rank(rows,n):
    piv={}
    for r in rows:
        r={k:v%p for k,v in r.items() if v%p}
        while r:
            k=min(r)
            if k in piv:
                q=piv[k]; f=r[k]
                for a,b in q.items():
                    x=(r.get(a,0)-f*b)%p
                    if x: r[a]=x
                    else: r.pop(a,None)
            else:
                i=pow(r[k],p-2,p); piv[k]={a:b*i%p for a,b in r.items()}; break
    return len(piv)
def ear(turns):
    """m triangles in a row; turns[i] = which of the two other edges (0 left, 1 right) carries the outer leg of triangle i. t_v = |000> + singlets anticlockwise (i, i+1)."""
    m=len(turns); T=[((0,0,0),1)]
    for i in range(3):
        for s in (1,2): x=[0,0,0]; x[i]=s; x[(i+1)%3]=3-s; T.append((tuple(x),1 if s==1 else -1))
    # triangle i: edge 0 = back, anticlockwise 1, 2; outer = 1 or 2, forward = the other one
    st={((),()):{(x0,):0 for x0 in ()}}; rows={}
    states=[(None,(),(),1)]                      # (forward virtual index, labels, spins, amplitude); amplitude sums by dictionary
    cur={(None,(),()):1}
    for i,t in enumerate(turns):
        nx={}; o,f=(1,2) if t==0 else (2,1)
        for (b,lab,spin),a in cur.items():
            for x,c in T:
                back,out,fw=x[0],x[o],x[f]
                if b is None: sp=(('w',back),)                          # omega leg: every value is a separate row
                else:
                    if (b==0)==(back==0): continue                      # an inner edge is used at exactly one end
                    sp=(b or back,)
                for y in (0,1,2):                                       # label y: 0 = the spin of the leg is used here, s = it is outside in state s
                    if (y==0)==(out==0): continue
                    k=(fw,lab+(y,),spin+sp+(out or y,)); nx[k]=nx.get(k,0)+a*c
        cur=nx
    for (fw,lab,spin),a in cur.items(): rows.setdefault(spin+(('w',fw),),{})[sum(y*3**i for i,y in enumerate(lab))]=a
    return rank(list(rows.values()),3**m),3**m
def cells():
    """all windows: at O the cut lines leave a gap (left, right) in {(3,3),(1,2),(2,1),(1,1)}; at O1 = any set of cut coarse edges (31), one step more or less; j = 0,1,2"""
    fine=lambda o,d,a=0,b=3: {frozenset((add(mul(o,3),mul(D[d%6],t)),add(mul(o,3),mul(D[d%6],t+1)))) for t in range(a,b)}
    P=TR(QS)
    for (l,r) in ((3,3),(1,2),(2,1),(1,1)):
        for k in range(32):
            A=[d for i,d in enumerate((4,5,0,1,2)) if k>>i&1]
            for j in range(3):
                M=set(); 
                for d in {l,-r%6}: M|=fine((0,0),d)
                if (l,r)!=(3,3): M|=fine((0,0),l+3 if l+r==3 else l)
                for d in A: M|=fine((1,0),d)
                M|=fine((0,0),0,0,j); T={frozenset(add(q,(j,0)) for q in t) for t in P}; E={}
                for t in T:
                    for e in itertools.combinations(t,2): E.setdefault(frozenset(e),[]).append(t)
                w=frozenset(((j,0),(j+1,0))); X={E[w][0]}; st=[E[w][0]]
                while st:
                    t=st.pop()
                    for e in itertools.combinations(t,2):
                        e=frozenset(e)
                        if e not in M:
                            for y in E[e]:
                                if y not in X: X.add(y); st.append(y)
                yield (l,r),A,j,X,E,M
def build(X,E,M):
    """ear decomposition: repeat the shortest path of new triangles between two closed ends; returns the lengths, or None"""
    Y=set(); L=[]
    nb=lambda t:[(frozenset(e),[y for y in E[frozenset(e)] if y!=t]) for e in itertools.combinations(t,2)]
    def closed(t): return [e for e,y in nb(t) if (e in M and y) or (e not in M and y and y[0] in Y)]
    while Y!=X:
        best=None
        for s in X-Y:
            c=closed(s)
            if not c: continue
            if len(c)>=2: best=[s]; break
            seen={s:None}; q=[s]; hit=None
            while q and hit is None:
                n=[]
                for t in q:
                    for e,y in nb(t):
                        if e in M or not y or y[0] in Y or y[0] not in X or y[0] in seen: continue
                        seen[y[0]]=t
                        if closed(y[0]): hit=y[0]; break
                        n.append(y[0])
                    if hit is not None: break
                q=n
            if hit is not None:
                path=[]; t=hit
                while t is not None: path.append(t); t=seen[t]
                if best is None or len(path)<len(best): best=path
        if best is None: return None
        Y|=set(best); L.append(len(best))
    return L
if __name__=='__main__':
    ok=True; mx=int(sys.argv[1]) if len(sys.argv)>1 else 5
    for m in range(1,mx+1):
        R={tuple(t):ear(t) for t in itertools.product((0,1),repeat=m)}; g=all(a==b for a,b in R.values()); ok&=g; print('ears with',m,'triangles: rank full for all',len(R),'shapes:',g,'' if g else [k for k,v in R.items() if v[0]!=v[1]][:4],flush=True)
    n=0; bad=[]; longest=0; nocut=0
    for gap,A,j,X,E,M in cells():
        L=build(X,E,M); n+=1
        if L is None: bad.append((gap,A,j))
        else: longest=max(longest,max(L))
    print('RESULT ears: windows',n,'without ear decomposition',len(bad),bad[:5],'longest ear',longest,'| lemma A up to',mx,ok)
