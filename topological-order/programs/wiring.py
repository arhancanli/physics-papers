# Wiring of the L x L torus (L even, at least 6): links, corners and ground degeneracy, by linear algebra over GF(2) on Pauli strings. Control: down and left exchanged.
import sys
XD=[{'r':1,'u':3,'l':4,'d':2},{'u':1,'l':3,'r':2,'d':4}]; ZD=[{'r':3,'u':1,'l':2,'d':4},{'l':1,'u':3,'r':4,'d':2}]
OP={'r':'l','l':'r','u':'d','d':'u'}; ST={'r':(1,0),'u':(0,1),'l':(-1,0),'d':(0,-1)}
def run(L,XD,ZD):
    q=lambda x,y,a:4*((x%L)+L*(y%L))+a-1; par=lambda x,y:(x+y)%2; link={'X':{},'Z':{}}
    for T,D in (('X',XD),('Z',ZD)):
        for x in range(L):
            for y in range(L):
                for d in 'ru': dx,dy=ST[d]; link[T][(x,y,d)]=(1<<q(x,y,D[par(x,y)][d]))|(1<<q(x+dx,y+dy,D[par(x+dx,y+dy)][OP[d]]))
    full=(1<<4*L*L)-1; ok=True
    for T in 'XZ':
        acc=0; tot=0
        for m in link[T].values(): acc|=m; tot+=bin(m).count('1')
        ok&=acc==full and tot==4*L*L                                   # each qubit in exactly one outer X- and one outer Z-link
    pairs=[tuple(i for i in range(4*L*L) if m>>i&1) for T in 'XZ' for m in link[T].values()]; ok&=len(set(pairs))==len(pairs)
    bad=0
    for x in range(L):
        for y in range(L):
            typ='X' if par(x,y)==0 else 'Z'                              # type of the square with lower left corner (x,y)
            for T in 'XZ':
                m=link[T][(x,y,'r')]^link[T][(x+1 if x+1<L else 0,y,'u')]^link[T][(x,(y+1)%L,'r')]^link[T][(x,y,'u')]
                for (a,b) in ((x,y),(x+1,y),(x+1,y+1),(x,y+1)):
                    c=tuple(i+1 for i in range(4) if m>>q(a,b,i+1)&1); g=({(1,2),(3,4)} if T=='X' else {(1,3),(2,4)}); lo=({(1,3),(2,4)} if T=='X' else {(1,2),(3,4)})
                    bad+= c not in (lo if T==typ else g)
    # rank of the squares acting on logical qubits
    def rank(R):
        B={}
        for v in R:
            while v:
                h=v.bit_length()
                if h in B: v^=B[h]
                else: B[h]=v; break
        return len(B)
    sq=lambda x,y:sum(1<<((a%L)+L*(b%L)) for a,b in ((x,y),(x+1,y),(x+1,y+1),(x,y+1)))
    rk=[rank([sq(x,y) for x in range(L) for y in range(L) if par(x,y)==e]) for e in (0,1)]
    return ok,bad,L*L-sum(rk)
for L in (6,8,10): print("L=%d: links one per qubit and pairwise distinct: %s; wrong corners: %d; log2 of the ground degeneracy: %d"%((L,)+run(L,XD,ZD)))
X2=[dict(D) for D in XD]; X2[0]['l'],X2[0]['d']=X2[0]['d'],X2[0]['l']; print("control (down/left exchanged on one sublattice): wrong corners %d (must be > 0)"%run(6,X2,ZD)[1])
