"""Draws the pictures of the paper from the definitions of Section 2 (exact lattice coordinates) and writes ../figures.tex. Prints the numbers of sites, triangles and legs that the text quotes."""
import itertools,random,math,os
U=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]; add=lambda p,q,k=1:(p[0]+k*q[0],p[1]+k*q[1]); XY=lambda p:(p[0]+p[1]/2,p[1]*math.sqrt(3)/2)
tri=lambda p:[frozenset((p,add(p,U[k]),add(p,U[(k+1)%6]))) for k in range(6)]; steps=lambda t:[frozenset(c) for c in itertools.combinations(sorted(t),2)]
mid=lambda e:tuple(sum(XY(p)[i] for p in e)/len(e) for i in (0,1)); c=lambda q:'(%.3f,%.3f)'%q; out=[]
def count(T):
    n={}
    for t in T:
        for e in steps(t): n[e]=n.get(e,0)+1
    return n
# ---------- figure 1: a covering, and the region F of one term
def cover(seed):
    P=[(x,y) for x in range(-3,8) for y in range(-1,6) if -.6<=x+y/2<=6.6]; T=set(t for p in P for t in tri(p)); T={t for t in T if all(-.9<=XY(p)[0]<=7.2 and -.4<=XY(p)[1]<=4.4 for p in t)}
    n=count(T); need=[e for e in n if n[e]==2]; own={e:[t for t in T if e in steps(t)] for e in n}; rnd=random.Random(seed); used=set(); done=set(); pairs=[]
    def go():
        rest=[e for e in need if e not in used]
        if not rest: return True
        def opts(e): return [(t,f) for t in own[e] if t not in done for f in steps(t) if f!=e and f not in used]
        e=min(rest,key=lambda e:(len(opts(e)),rnd.random())); o=opts(e); rnd.shuffle(o)
        for t,f in o:
            used.update((e,f)); done.add(t); pairs.append((e,f))
            if go(): return True
            used.difference_update((e,f)); done.discard(t); pairs.pop()
        return False
    assert go(); return T,n,pairs
T,n,pairs=cover(5); o=['\\newcommand{\\FigCover}{\\begin{tikzpicture}[scale=0.92,line cap=round]']
for t in T: o.append('\\draw[gray!65] '+'--'.join(c(mid(e)) for e in steps(t))+'--cycle;')
for a,b in pairs: o.append('\\draw[blue!65!black,line width=2.6pt] %s--%s;'%(c(mid(a)),c(mid(b))))
for e in n: o.append('\\fill %s circle(1.5pt);'%c(mid(e)))
o.append('\\end{tikzpicture}}'); out+=o
F=set(t for p in ((0,0),(1,1),(-1,2),(0,3)) for t in tri(p)); nF=count(F); S=[mid(e) for e in nF]; dist=max(math.dist(a,b) for a in S for b in S)*2
print('F: triangles',len(F),'sites',len(nF),'legs',sum(v==1 for v in nF.values()),'largest distance of two spins in units of the nearest-neighbour distance %.3f'%dist)
bg=set(t for x in range(-4,5) for y in range(-2,6) for t in tri((x,y)) if all(-2.05<=XY(p)[0]<=3.6 and -1.8<=XY(p)[1]<=4.4 for p in t)); o=['\\newcommand{\\FigTerm}{\\begin{tikzpicture}[scale=0.66,line cap=round]']
for t in bg: o.append('\\draw[gray!55] '+'--'.join(c(mid(e)) for e in steps(t))+'--cycle;')
for i,p in enumerate(((0,0),(1,1),(-1,2),(0,3))):
    for t in tri(p): o.append('\\draw[blue!60!black,fill=blue!%d,line width=.8pt] '%(12+10*(i%2))+'--'.join(c(mid(e)) for e in steps(t))+'--cycle;')
for e in nF: o.append('\\fill %s circle(2pt);'%c(mid(e)))
o.append('\\end{tikzpicture}}'); out+=o
# ---------- figure 2: windows
Q=[(x,0) for x in range(-1,3)]+[(x,1) for x in range(-2,3)]+[(x,2) for x in range(-2,2)]+[(x,-1) for x in range(-1,4)]+[(x,-2) for x in range(0,4)]; TQ=set(t for p in Q for t in tri(p)); nQ=count(TQ)
print('patch: hexagons',len(Q),'triangles',len(TQ),'legs',sum(v==1 for v in nQ.values()))
ray=lambda P,d,k:[frozenset((add(P,U[d],i),add(P,U[d],i+1))) for i in range(k)]
def window(name):
    j=int(name[1]) if name!='S' else None
    cut=set(ray((0,0),3,4)) if name=='S' else set(ray((0,0),3,j))|set(ray((-j,0),1 if name[0]=='W' else 2,3))|set(ray((-j,0),5,3))
    own={}
    for t in TQ:
        for e in steps(t): own.setdefault(e,[]).append(t)
    w=frozenset(((0,0),(1,0))); C={own[w][0]}; q=list(C)
    while q:
        t=q.pop()
        for e in steps(t):
            if e in cut: continue
            for s in own[e]:
                if s not in C: C.add(s); q.append(s)
    legs=[e for t in C for e in steps(t) if len(own[e])==1 and e not in cut]; return C,cut,legs,w,own
for name,want in (('S',20),('T0',11),('T1',13),('T2',15),('W0',8),('W1',10),('W2',12)):
    C,cut,legs,w,own=window(name); print('window',name,'triangles',len(C),'open legs',len(legs)); assert len(legs)==want
    if name in ('T1','W1'): continue
    o=['\\newcommand{\\Fig%s}{\\begin{tikzpicture}[scale=0.62,line cap=round]'%name.replace('0','zero').replace('2','two')]
    for t in TQ: o.append('\\filldraw[fill=%s,draw=gray!50,line width=.3pt] '%('blue!14' if t in C else 'white')+'--'.join(c(XY(p)) for p in sorted(t))+'--cycle;')
    for e in legs:
        a,b=sorted(e); o.append('\\draw[blue!70!black,line width=1.3pt] %s--%s;'%(c(XY(a)),c(XY(b))))
    for e in cut:
        a,b=sorted(e)
        if all(-2.7<=XY(p)[0]<=3.2 and abs(XY(p)[1])<=2.7 for p in e): o.append('\\draw[black,line width=2.2pt] %s--%s;'%(c(XY(a)),c(XY(b))))
    a,b=sorted(w); o.append('\\draw[red!75!black,line width=2.4pt] %s--%s;'%(c(XY(a)),c(XY(b)))); o.append('\\node[red!75!black,above,font=\\small] at (.5,.02) {$w$};'); o.append('\\end{tikzpicture}}'); out+=o
# ---------- figure 3: a loss and the new plan on the coarse lattice (one drawn step = one coarse edge)
path=lambda p,rs:[p]+[p:=add(p,U[d%6]) for d,L in rs for _ in range(L)]
old=path((-7,-1),((0,3),(1,1),(0,3))); front=old[-1]; plan=path(front,((0,6),(-1,3))); dead=[add(front,(x,y)) for x in range(-4,5) for y in range(-4,5) if not(x<=-3 or x+y<=-3 or y>=3 or y<=-3 or x+y>=3 or x>=3)]
assert len(dead)==19; tip=add(old[4],U[1]); new=path(tip,((1,2),(0,7),(-1,4)))
o=['\\newcommand{\\FigRule}{\\begin{tikzpicture}[scale=0.56,line cap=round,line join=round]']
box=[(x,y) for x in range(-12,12) for y in range(-6,8) if -8.2<=XY((x,y))[0]<=6.6 and -3.6<=XY((x,y))[1]<=3.7]
for p in box: o.append('\\fill[gray!60] %s circle(.9pt);'%c(XY(p)))
for p in dead: o.append('\\fill[red!55] %s circle(3pt);'%c(XY(p)))
L=lambda P,st:o.append('\\draw[%s] '%st+'--'.join(c(XY(p)) for p in P)+';')
L(old,'black,line width=2pt'); L([old[3],add(old[3],U[0])],'black,line width=2pt'); L([old[4],tip],'black,line width=2pt'); L(plan,'black,dashed,line width=.9pt'); L(new,'blue!70!black,dashed,line width=1.3pt'); L([front,add(front,U[0])],'red!75!black,line width=2.4pt')
o.append('\\node[below,font=\\small] at %s {$O$};'%c(add((0,0),(XY(front)[0]-.1,XY(front)[1])))); o.append('\\node[blue!70!black,font=\\small] at %s {$N$};'%c((XY(new[5])[0],XY(new[5])[1]+.45))); o.append('\\node[font=\\small] at %s {$F$};'%c((XY(plan[5])[0],XY(plan[5])[1]-.45))); o.append('\\node[font=\\small] at %s {$C$};'%c((XY(old[1])[0],XY(old[1])[1]+.45)))
o.append('\\end{tikzpicture}}'); out+=o
open(os.environ.get('FIGOUT') or os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','figures.tex'),'w').write('% written by programs/figures.py\n'+'\n'.join(out)+'\n'); print('RESULT figures written')
