# The clusters as lists of points, and input lines for prog1.  usage: python3 clusters.py CASE [CASE ...],  CASE = name:g[:flow]
import sys, itertools
from fractions import Fraction
def ball(d,r,m=9): return [p for p in itertools.product(range(-r,r+1),repeat=d) if sum(map(abs,p))<=m]
def box(*sides): return list(itertools.product(*[range(a,b+1) for a,b in sides]))
o2,o3=(0,0),(0,0,0)
C={ # name: (points, z, w, pairs)
 'two':(box((-1,0),(0,0)),o2,(-1,0)), 'plus5':(ball(2,1,1),o2,(-1,0)), 'square9':(box((-1,1),(-1,1)),o2,(-1,0)), 'square16':(box((-2,1),(-2,1)),(-1,-1),(-2,-1)),
 'rect20':(box((-2,1),(-2,2)),(-1,0),(-2,0)), 'square21':([p for p in box((-2,2),(-2,2)) if abs(p[0])+abs(p[1])<4],o2,(-1,0)), 'square25':(box((-2,2),(-2,2)),o2,(-1,0)),
 'star7':(ball(3,1,1),o3,(-1,0,0)), 'box18':(box((-1,1),(-1,1),(-1,0)),o3,(0,0,-1)), 'cube19':(ball(3,1,2),o3,(-1,0,0)), 'ball25':(ball(3,2,2),o3,(-1,0,0)),
 'cube25':([p for p in box((-1,1),(-1,1),(-1,1)) if p not in ((-1,-1,-1),(-1,1,1))],o3,(-1,0,0))}
for k in range(1,8): C['chain%d'%(2*k+1)]=(box((-k,k)),(0,),(-1,))
def line(name,g,flow):
    P,z,w=C[name]; P=sorted(P); g=Fraction(g); d=len(z); pr=[]
    for q in ([(1,)+(0,)*(d-1)]+([(1,1)] if d==2 else [])):
        t=tuple(a+b for a,b in zip(z,q)); pr+=[(P.index(z),P.index(t))] if t in P else []
    return f"{name}@{float(g):g} {d} {len(P)} "+' '.join(str(c) for p in P for c in p)+f" {g.numerator} {g.denominator} {P.index(z)} {P.index(w) if flow else -1} {len(pr)} "+' '.join(f"{a} {b}" for a,b in pr)
if __name__=='__main__':
    for a in sys.argv[1:]: q=a.split(':'); print(line(q[0],q[1],len(q)>2))
