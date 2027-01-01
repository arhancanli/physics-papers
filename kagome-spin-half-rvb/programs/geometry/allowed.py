"""allowed.py : Lemma 6.1 (iv), all lists with controls (exact integers). Own windows, written from Section 2.3 of the text: triangles = sorted triples of lattice points, steps = sorted pairs.
Every line gives the number of edges and the number of edges whose windows have a triangle or an uncut step in common with the lost cell (clash)."""
import sys,resource
U=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
def go(p,d,k=1): u=U[d%6]; return (p[0]+k*u[0],p[1]+k*u[1])
def side(p,q): return (p,q) if p<q else (q,p)
def tri(p,d): return tuple(sorted((p,go(p,d),go(p,d+1))))
def sides(T): return (T[0],T[1]),(T[0],T[2]),(T[1],T[2])
Q=[(x,y) for y,a,b in ((0,-1,2),(1,-2,2),(2,-2,1),(-1,-1,3),(-2,0,3)) for x in range(a,b+1)]
def fine(X,d,n=3,t0=0):
    """the steps t0..n-1 of the coarse edge (X,d)"""
    c=(3*X[0],3*X[1]); return [side(go(c,d,i),go(c,d,i+1)) for i in range(t0,n)]
PM={}
def patch(X,d,t):
    k=(X,d%6,t)
    if k not in PM:
        c=go((3*X[0],3*X[1]),d,t); own={}
        for a,b in Q:
            p=go(go(c,d,a),d+1,b)
            for i in range(6):
                T=tri(p,i)
                for s in sides(T): own.setdefault(s,set()).add(T)
        PM[k]=(side(c,go(c,d)),own)
    return PM[k]
def window(X,d,t,M):
    w,own=patch(X,d,t); cut=(set(M)|set(fine(X,d,t)))-{w}; W=set(own[w]); st=list(W); op=set()
    while st:
        for s in sides(st.pop()):
            if s in cut: continue
            op.add(s)
            for T in own[s]:
                if T not in W: W.add(T); st.append(T)
    return W,op
def clash(X,d,M,L): return any(not W.isdisjoint(L[0]) or not o.isdisjoint(L[1]) for W,o in (window(X,d,t,M) for t in range(3)))
A=(-3,-2,-2);B=(3,3,4)
def dead(p,j): x,y=p; return not(x<=A[j] or x+y<=A[j] or y>=3 or y<=-3 or x+y>=B[j] or x>=B[j])
def cuts(m,line,ext=()):
    """ray of the lost edge from S0=(-m,0) to O, older line at S0 cut for one coarse edge on both sides, further pieces ext=[(node,direction)]"""
    S=(-m,0); M=set(); N={(1,0)}
    for X,d in [((-t,0),0) for t in range(1,m+1)]+([(S,line),(S,line+3)] if line is not None else [])+list(ext): M|=set(fine(X,d)); N|={X,go(X,d)}
    return M,N|{(0,0)}
R=range(-7,9); ED=[((x,y),d) for x in R for y in R for d in range(6)]
def run(name,ms,lines,ext,reg,js=(0,1,2)):
    n=b=0; ex=None
    for m in ms:
        for l in lines:
            M,N=cuts(m,l,ext(m))
            for j in js:
                L=window((0,0),0,j,M)
                for X,d in ED:
                    Y=go(X,d)
                    if X in N or Y in N or not(dead(X,j) or dead(Y,j)) or not any(f(X) and f(Y) for f in reg(m,l)): continue
                    n+=1
                    if clash(X,d,M,L): b+=1; ex=ex or (m,l,j,X,d)
    print('%-64s edges %4d  clash %3d %s'%(name,n,b,ex or ''))
def Yset(m,l): return [lambda p:p[0]<=-1-m,lambda p:p[0]+p[1]<=-2-m] if l==1 else [lambda p:p[0]+p[1]<=-1-m,lambda p:p[0]<=-2-m]
up=lambda m,l:[lambda p:p[1]>=2]; dg=lambda m,l:[lambda p:p[0]+p[1]>=3]
def roof(a): return lambda m:[((x,1),3) for x in range(-min(m,2),a+1)]
D3=[((3,-1),2),((2,0),2),((1,1),2)]
if __name__=='__main__':
    def legs(ds,t):
        O=(0,0); M=set()
        for d in ds: M|=set(fine(O,d))
        W,op=window(O,0,t,M); own=patch(O,0,t)[1]; return sum(len(own[s])==1 for s in op)
    # S: the line behind w cut; T: line u2/u5 through O; W: directions u1, u5
    print('patch',len({T for v in patch((0,0),0,0)[1].values() for T in v}),'legs S',legs([3],0),'T',[legs([2,5],t) for t in range(3)],'W',[legs([1,5],t) for t in range(3)],'(text: 62; 20; 11 13 15; 8 10 12)')
    for j in range(3):
        L=window((0,0),0,j,set()); bad=[(X,d) for X,d in ED if X!=(0,0) and go(X,d)!=(0,0) and not dead(X,j) and not dead(go(X,d),j) and clash(X,d,set(),L)]
        print('Z_%d: %d nodes, clashing edges with both ends outside: %d'%(j,sum(dead((x,y),j) for x in R for y in R),len(bad)))
    no=lambda m:[]
    run("(iv)(a)  m=0..4",range(5),(1,5),no,Yset); run("  control: older line not cut, m=0,1",(0,1),(None,),no,lambda m,l:Yset(m,1)+Yset(m,5))
    run("(iv)(b) m=0..4, roof to (2,1)",range(5),(1,5),roof(2),up); run("  control: no roof, m=0..2",range(3),(1,5),no,up)
    run("(iv)(b) m=0 with roof to (1,1) only (must it fail?)",(0,),(1,5),roof(1),up)
    run("l_0=0: y>=2, roof to (1,1), m=1..4",range(1,5),(1,5),roof(1),up); run("  control: roof to (0,1)",range(1,5),(1,5),roof(0),up); run("  control: no roof",range(1,5),(1,5),no,up)
    run("(iv)(c) l_0=0: x+y>=3, three edges on x+y=2, m=1..4",range(1,5),(1,5),lambda m:D3,dg); run("  control: none of the three",range(1,5),(1,5),no,dg)
    for i in range(3): run("  without %s"%(D3[i],),range(1,5),(1,5),lambda m:[e for k,e in enumerate(D3) if k!=i],dg)
    run("(iv)(c) older line not used",range(1,5),(None,),lambda m:D3,dg); run("(iv)(c) also for m=0",(0,),(1,5),lambda m:D3,dg)
    print('peak MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20)
