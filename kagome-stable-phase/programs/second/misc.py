# second program set, written separately: counts of the terms by an own route (steps as midpoints, doubled coordinates), colouring, weights; four classes on small tori (Gram matrix); model tests of Lemma 1.
import sys, itertools, numpy as np
T0=lambda x,y,up:[(2*x+1,2*y),(2*x,2*y+1),(2*x+1,2*y+1)] if up else [(2*x+1,2*y+2),(2*x+2,2*y+1),(2*x+1,2*y+1)]   # up: corners (x,y),(x+1,y),(x,y+1); down: (x+1,y+1),(x+1,y),(x,y+1); steps by doubled midpoints
def around(x,y): return [(x,y,1),(x-1,y,1),(x,y-1,1),(x-1,y,0),(x,y-1,0),(x-1,y-1,0)]
F=set()
for c in ((0,0),(1,1),(-1,2),(0,3)): F|=set(around(*c))
S={}
for t in F:
    for e in T0(*t): S[e]=S.get(e,0)+1
P={(x,y) for x in range(-6,8) for y in range(-6,8) if set(around(x,y))<=F}
ty=lambda e:(e[0]%2,e[1]%2)
print("triangles",len(F),"sites",len(S),"hexagons inside",len(P),"sites by type",{k:sum(ty(e)==k for e in S) for k in ((1,0),(0,1),(1,1))})
sites=set(S); nb={(a,b) for a in range(-15,16) for b in range(-15,16) if (a,b)!=(0,0) and any((x+2*a,y+2*b) in sites for x,y in sites)}; print("terms sharing a site: g =",len(nb))
ok=[(d,b) for d in (1,3,5,15) for b in range(15//d) if not any(y%d==0 and (x-b*(y//d))%(15//d)==0 for x,y in nb)]; print("sublattices of index 15 without common sites:",ok)
par=lambda m,n:set(sum([around(i-j,i+2*j) for i in range(m) for j in range(n)],[]))
for (m,n) in ((3,3),(4,5),(6,6)):
    R=par(m,n); wins=[set(sum([around(i-j,i+2*j) for i in range(a,a+3) for j in range(b,b+3)],[])) for a in range(m-2) for b in range(n-2)]
    tr=[{(x+a,y+b,u) for x,y,u in F} for a in range(-12,14) for b in range(-2,26)]; ins=[f for f in tr if f<=R]; mult=[sum(f<=w for w in wins) for f in ins]
    full=[4 if len({((x)) for x in ()})==0 and any(f=={(x+i-j,y+i+2*j,u) for x,y,u in F} for i in range(-2,m) for j in range(-2,n)) else 1 for f in ins]
    print(f"parallelogram {m}x{n}: terms inside {len(ins)}, each in at least one 3x3 window: {min(mult)>=1}, sum of weights per term between {min(a/b for a,b in zip(mult,full))} and {max(a/b for a,b in zip(mult,full))}")
# four classes on tori: reuse of the layer programs of cyl.py
src=open(sys.argv[1]).read().split("def run(c,H):")[0]; exec(src)
for c in (2,3):
    A0,A1,_=layer(c); G=glue(c); D=3**c; sg=(1,-1); nz=np.array([sum(x!=0 for x in t)%2 for t in itertools.product(range(3),repeat=c)])
    for h in (2,3,4,6,8,12):
        g4=np.zeros((4,4))
        for t in (0,1):
            for u in (0,1):
                M=np.linalg.matrix_power(two(A0+sg[t]*A1,A0+sg[u]*A1)@G,h); d=np.diagonal(M).reshape(D,D) if False else np.array([M[i,i] for i in range(D*D)]).reshape(D,D)
                for p in (0,1):
                    for q0 in (0,1): g4[2*p+t,2*q0+u]=d[np.ix_(nz==p,nz==q0)].sum()
        w=np.linalg.eigvalsh((g4+g4.T)/2); n=np.sqrt(np.abs(np.diag(g4))); print(f"torus {c} x {h} ({3*c*h} spins): eigenvalues of the normalised Gram matrix of the four classes",np.round(np.linalg.eigvalsh(g4/np.outer(n,n)),6) if n.min()>1e-9 else ("norms",n))
print("RESULT misc done")
