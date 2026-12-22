# Honeycomb model, one dominant coupling. H = -sum_z ZZ - lam*ax*sum_x XX - lam*ay*sum_y YY.
# Part 1: ALL words of orders 1..4 (Bloch expansion) on whole tori of dimers, exact fractions, no assumption on which words survive.
# Part 2: exact diagonalisation of one hexagon with its four dimers (8 spins). Red controls must be REFUSED.
import sys, itertools
from fractions import Fraction as F
from collections import defaultdict
import numpy as np
ok=True
def rep(n,t,x=''):
    global ok; ok&=bool(t); print(('PASS ' if t else 'FAIL ')+n,x,flush=True)
# Pauli string: (x,z,ph) = i^ph * prod X^x Z^z, sites are bits
def mul(p,q): return (p[0]^q[0],p[1]^q[1],(p[2]+q[2]+2*bin(p[1]&q[0]).count('1'))%4)
def pauli(d):
    r=(0,0,0)
    for s,c in d: r=mul(r,{'X':(1<<s,0,0),'Z':(0,1<<s,0),'Y':(1<<s,1<<s,1)}[c])
    return r
class Torus:                                   # cells Z^2/<v1,v2>, dimers = cells, spins 2c (black), 2c+1 (white)
    def __init__(s,v1,v2,kind='YY'):
        D=abs(v1[0]*v2[1]-v1[1]*v2[0]); s.D=D
        det=v1[0]*v2[1]-v1[1]*v2[0]
        def red(a,b):                          # canonical representative
            best=None
            u=(a*v2[1]-b*v2[0])*(1 if det>0 else -1)%D; w=(-a*v1[1]+b*v1[0])*(1 if det>0 else -1)%D
            return (u,w)
        s.red=red; idx={}; s.pt=[]
        for a in range(D):
            for b in range(D):
                k=red(a,b)
                if k not in idx: idx[k]=len(s.pt); s.pt.append((a,b))
        assert len(s.pt)==D
        s.c=lambda a,b: idx[red(a,b)]
        s.links=[]
        for i,(a,b) in enumerate(s.pt):
            j=s.c(a+1,b); s.links.append((pauli([(2*i,'X'),(2*j+1,'X')]),(1<<i)^(1<<j),0))
            j=s.c(a,b+1); s.links.append((pauli([(2*i,kind[0]),(2*j+1,kind[1])]),(1<<i)^(1<<j),1))
    def W(s,i):                                # hexagon operator, outward link types
        a,b=s.pt[i]; r1,r2,r3=s.c(a+1,b),s.c(a,b+1),s.c(a+1,b+1)
        return pauli([(2*i,'Z'),(2*r3+1,'Z'),(2*r1+1,'Y'),(2*r1,'X'),(2*r2,'Y'),(2*r2+1,'X')])
def compress(p,D):                             # Pauli string that commutes with every ZZ -> (pseudospin string, phase i^k)
    x,z,ph=p; out=[]; k=ph
    for i in range(D):
        xa,xb,za,zb=x>>2*i&1,x>>2*i+1&1,z>>2*i&1,z>>2*i+1&1
        assert xa==xb
        # X^a Z^b per spin; on span(uu,dd): Z_A=Z_B=tz, X_A X_B=tx ; X^xZ^za X^xZ^zb = (XX)^x Z^(za+zb)
        zz=(za+zb)%2
        if xa and zz: k+=3; out.append((i,'Y'))  # tx tz = -i ty
        elif xa: out.append((i,'X'))
        elif zz: out.append((i,'Z'))
    return tuple(out),k%4
def orders(T):
    """returns dict order-> {(string,nx): coefficient}, S=-Q/K, Bloch with PVP=0"""
    L=T.links; D=T.D; res={1:defaultdict(F),2:defaultdict(F),3:defaultdict(F),4:defaultdict(F)}
    by=defaultdict(list)
    for l in L: by[l[1]].append(l)
    pc=lambda m: bin(m).count('1')
    def add(o,p,nx,c):
        st,k=compress(p,D); assert k%2==0; res[o][(st,nx)]+=c*(1 if k==0 else -1)
    if by.get(0): 
        for l in by[0]: add(1,l[0],1-l[2],F(-1))
    n2=defaultdict(F)                          # P V S^2 V P
    for l4 in L:
        m4=l4[1]
        if not m4: continue
        k4=2*pc(m4)
        for l1 in by.get(m4,()):
            p=mul(l1[0],l4[0]); add(2,p,2-l1[2]-l4[2],F(-1,k4)); st,k=compress(p,D); n2[(st,2-l1[2]-l4[2])]+=F(1,k4*k4)*(1 if k==0 else -1)
        for l3 in L:
            m3=m4^l3[1]
            if not m3: continue
            k3=2*pc(m3); p34=mul(l3[0],l4[0])
            for l1 in by.get(m3,()): add(3,mul(l1[0],p34),3-l1[2]-l3[2]-l4[2],F(-1,k3*k4))
            for l2 in L:
                m2=m3^l2[1]
                if not m2 or m2 not in by: continue
                k2=2*pc(m2); p234=mul(l2[0],p34)
                for l1 in by[m2]: add(4,mul(l1[0],p234),4-l1[2]-l2[2]-l3[2]-l4[2],F(-1,k2*k3*k4))
    e2=res[2]
    if all(st==() for st,_ in e2) and all(st==() for st,_ in n2):
        for (s1,n1),c1 in n2.items():
            for (s2,nn),c2 in e2.items(): res[4][((),n1+nn)]-=c1*c2
    else: res['nonscalar2']=True
    for o in (1,2,3,4): res[o]={k:v for k,v in res[o].items() if v}
    return res
def verdict(T,show=False):
    r=orders(T); D=T.D
    bad={o:sum(1 for (st,_) in r[o] if st) for o in (1,2,3)}
    plaq={}
    for i in range(D):
        st,k=compress(T.W(i),D); assert k%2==0; plaq[st]=1 if k==0 else -1
    four={k:v for k,v in r[4].items() if k[0]}
    good=all(st in plaq and nx==2 and c==F(-1,16)*plaq[st] for (st,nx),c in four.items()) and len(four)==D==len(plaq)
    e2={nx:c/D for (st,nx),c in r[2].items() if st==()}; e4={nx:c/D for (st,nx),c in r[4].items() if st==()}
    return bad,good,len(four),e2,e4,four,plaq
print('PART 1: all words, exact; orders 1,2,3 must be scalars, order 4 = scalar - (1/16) ax^2 ay^2 sum_p W_p')
e=[]
for name,v1,v2 in [('5x5',(5,0),(0,5)),('6x6',(6,0),(0,6)),('13 cells (2,3),(3,-2)',(2,3),(3,-2)),('18 cells (3,3),(3,-3)',(3,3),(3,-3)),('5x7',(5,0),(0,7))]:
    b,g,n,e2,e4,four,_=verdict(Torus(v1,v2)); e.append((e2,e4))
    rep(f'torus {name}: nonscalar strings at orders 1,2,3 = {b[1]},{b[2]},{b[3]}; order 4 has {n} nonscalar strings, all = -(1/16)W_p:',g and not any(b.values()))
rep('scalars per dimer do not depend on the torus: order 2 (key = power of ax)',all(x==e[0] for x in e),f'{ {k:str(v) for k,v in e[0][0].items()} }, order 4 { {k:str(v) for k,v in e[0][1].items()} }')
for name,v1,v2,k in [('3x3 (winding loops of 3 links)',(3,0),(0,3),'YY'),('4x4 (winding loops of 4 links)',(4,0),(0,4),'YY'),('5x5 with YY replaced by XX',(5,0),(0,5),'XX')]:
    b,g,n,e2,e4,four,_=verdict(Torus(v1,v2,k)); w=not(g and not any(b.values()))
    rep(f'red control {name}: REFUSED',w,f'(nonscalar at orders 1,2,3: {b[1]},{b[2]},{b[3]}; order 4: {n} strings, coefficients {sorted(set(str(v) for v in four.values()))})')
print('PART 2: one hexagon with its four dimers, 8 spins, exact diagonalisation')
sx=np.array([[0,1],[1,0]],complex); sy=np.array([[0,-1j],[1j,0]]); sz=np.diag([1,-1]).astype(complex); M={'X':sx,'Y':sy,'Z':sz}
def op(d):
    r=np.eye(1)
    d=dict(d)
    for s in range(8): r=np.kron(r,M[d[s]] if s in d else np.eye(2))
    return r
# dimers 0=r,1=r+n1,2=r+n2,3=r+n1+n2; spins 2d black, 2d+1 white
K=sum(np.eye(256)-op([(2*d,'Z'),(2*d+1,'Z')]) for d in range(4))
Wp=op([(0,'Z'),(7,'Z'),(3,'Y'),(2,'X'),(4,'Y'),(5,'X')])
def run(ax,ay,t='Y',drop=False,Kf=1):
    lx=[op([(0,'X'),(3,'X')]),op([(4,'X'),(7,'X')])]; ly=[op([(0,t),(5,t)]),op([(2,t),(7,t)])]
    if drop: ly=ly[:1]
    V=-ax*sum(lx)-ay*sum(ly); out=[]
    Wc=Wp
    if t=='X': Wc=lx[0]@lx[1]@ly[0]@ly[1]
    assert np.abs(Wc@V-V@Wc).max()<1e-12
    for lam in (.2,.1,.05):
        H=K+lam*V; ev=[]
        for s in (1,-1):
            w,U=np.linalg.eigh((np.eye(256)+s*Wc)/2); B=U[:,w>.5]; ev.append(np.linalg.eigvalsh(B.conj().T@H@B)[:8])
        within=max(np.ptp(ev[0]),np.ptp(ev[1])); out.append((lam,(ev[1].mean()-ev[0].mean())/lam**4,within))
    ext=[(4*out[i+1][1]-out[i][1])/3 for i in (0,1)]
    return out,ext[-1]
for ax,ay in ((1,1),(1,.7),(.5,1)):
    o,x=run(ax,ay); pr=ax**2*ay**2/8
    rep(f'hexagon ax={ax} ay={ay}: (E(W=-1)-E(W=+1))/lam^4 = '+' '.join(f'{v:.5f}' for _,v,_ in o)+f'  limit {x:.5f}  predicted {pr:.5f}; spread inside the two groups of 8: {max(w for *_,w in o):.1e}',abs(x-pr)<2e-4 and max(w for *_,w in o)<1e-12)
o,x=run(1,1,'X'); rep('red control hexagon with YY replaced by XX: REFUSED',abs(x-.125)>.01,f'limit {x:.4f} (5/8 expected), not 0.125')
o,x=run(1,1,drop=True); rep('red control hexagon with one link missing: REFUSED',abs(x-.125)>.01,f'limit {x:.1e}, not 0.125')
print('RESULT','ALL PASS' if ok else 'FAILURE'); sys.exit(not ok)
