"""Exact geometry of the coarse rule (integers only). Points = faces, lattice steps = edges, triangles = vertices.
(1) which cut coarse edges are seen by the S patch of a step; (2) forbidden zones; (3) which larger T patches are allowed."""
import sys,itertools
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
add=lambda p,q:(p[0]+q[0],p[1]+q[1]); mul=lambda p,t:(p[0]*t,p[1]*t)
def rot(p,k):
    for _ in range(k%6): p=(-p[1],p[0]+p[1])
    return p
def tris(p): return [frozenset((p,add(p,D[k]),add(p,D[(k+1)%6]))) for k in range(6)]
def edges_of(T): return {frozenset(x) for t in T for x in itertools.combinations(t,2)}   # all edges at the triangles of T: inner ones and legs
def inner(P): return {frozenset((p,add(p,d))) for p in P for d in D}
QS=[(a,0) for a in range(-1,3)]+[(a,1) for a in range(-2,3)]+[(a,2) for a in range(-2,2)]+[(a,-1) for a in range(-1,4)]+[(a,-2) for a in range(0,4)]
TR=lambda P:{t for p in P for t in tris(p)}
ES=edges_of(TR(QS)); assert len(TR(QS))==62
def place(E,o,d): return {frozenset(add(rot(p,d),o) for p in e) for e in E}
def coarse(o,d): return [add(mul(o,3),mul(D[d%6],t)) for t in range(4)]
if __name__=='__main__':
    # (1) coarse edges that have an inner edge of the patch of step j of (0,0)->(1,0)
    rng=range(-4,5); nodes=[(x,y) for x in rng for y in rng]
    for j in range(3):
        I=place(inner(QS),(j,0),0); seen={}
        for o in nodes:
            for d in range(3):
                c=coarse(o,d); n=sum(frozenset((c[t],c[t+1])) in I for t in range(3))
                if n: seen[(o,d)]=n
        bad=[k for k in seen if not ({k[0],add(k[0],D[k[1]])}&{(0,0),(1,0)})]
        at0=sorted({(k[1] if k[0]==(0,0) else k[1]+3) for k in seen if (0,0) in (k[0],add(k[0],D[k[1]]))}); at1=sorted({(k[1] if k[0]==(1,0) else k[1]+3) for k in seen if (1,0) in (k[0],add(k[0],D[k[1]]))})
        print('step',j,': cut coarse edges seen that do not end at O or O1:',bad,'| directions seen at O',at0,'at O1',at1)
        # for how many fine steps from O is each line seen (must be complete: 3 where it leaves the patch)
        print('      fine steps seen from O by direction',{d:max([t+1 for t in range(3) if frozenset((mul(D[d],t),mul(D[d],t+1))) in I],default=0) for d in range(1,6)})
    # (2) zones: coarse edges whose steps have a patch that shares an edge (legs included) with the lost patch
    for j in range(3):
        L=place(ES,(j,0),0); bl=set()
        for o in [(x,y) for x in range(-7,8) for y in range(-7,8)]:
            for d in range(6):
                if any(place(ES,add(mul(o,3),mul(D[d],t)),d)&L for t in range(3)): bl.add((o,d))
        import math
        fl=lambda a,b:a//b; ce=lambda a,b:-((-a)//b)
        dead=lambda p:not(p[0]<=fl(j-7,3) or p[1]>=3 or p[0]+p[1]>=ce(j+8,3) or p[0]>=ce(j+8,3) or p[1]<=-3 or p[0]+p[1]<=fl(j-7,3))
        wrong=[(o,d) for (o,d) in bl if not dead(o) and not dead(add(o,D[d]))]
        nd={(x,y) for x in range(-9,9) for y in range(-9,9) if dead((x,y))}; need={o for o in nd if all(((o,d) in bl) for d in range(6))}
        print('zone step',j,'dead nodes',len(nd),'| blocked coarse edges between live nodes:',wrong)
        # edges at live nodes keep all their cut steps
        I=place(inner(QS),(j,0),0); los=[(o,d) for o in [(x,y) for x in range(-6,7) for y in range(-6,7)] if not dead(o) for d in range(6) if any(frozenset((coarse(o,d)[t],coarse(o,d)[t+1])) in I for t in range(3))]
        print('      coarse edges at live nodes that lose a cut step:',los)
