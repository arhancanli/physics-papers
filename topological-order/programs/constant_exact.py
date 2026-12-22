# The constant c of Theorem 1.1 in Q(sqrt2) (exact fractions), and the links of Section 7.1 with explicit matrices. Wrong variants are marked "control".
import numpy as np, itertools
from fractions import Fraction as F
np.set_printoptions(precision=6,suppress=True)
s=[np.array([[0,1],[1,0]])/2,np.array([[0,-1j],[1j,0]])/2,np.array([[1,0],[0,-1]])/2]
def op(a,i,n): return np.kron(np.kron(np.eye(2**i),s[a]),np.eye(2**(n-1-i)))
S4=[[op(a,i,4) for a in range(3)] for i in range(4)]
dot=lambda A,B: sum(x@y for x,y in zip(A,B))
K=0.5*dot([sum(S4[i][a] for i in range(4)) for a in range(3)],[sum(S4[i][a] for i in range(4)) for a in range(3)])
w,v=np.linalg.eigh(K); print("tetrahedron levels",sorted(set(np.round(w,9))),"singlets",int((w<1e-9).sum()))
V=v[:,w<1e-9]
Z0=V.conj().T@dot(S4[0],S4[1])@V; z,u=np.linalg.eigh(Z0); V=V@u[:,::-1]           # Z=+1 first
pr=lambda A: V.conj().T@A@V
Zp=np.diag([1.,-1.]); X0=pr(dot(S4[0],S4[2])-dot(S4[0],S4[3]))*2/np.sqrt(3); V[:,1]=V[:,1]*(X0[0,1]/abs(X0[0,1])).conjugate(); 
Xp=np.array([[0,1.],[1,0]]); I=np.eye(2); err=0
n={(0,1):Zp,(2,3):Zp,(0,2):-Zp/2+np.sqrt(3)/2*Xp,(1,3):-Zp/2+np.sqrt(3)/2*Xp,(0,3):-Zp/2-np.sqrt(3)/2*Xp,(1,2):-Zp/2-np.sqrt(3)/2*Xp}
for (i,k),m in n.items(): err=max(err,abs(pr(dot(S4[i],S4[k]))-(-I/4+m/2)).max())
for i in range(4):
  for a in range(3): err=max(err,abs(pr(S4[i][a])).max(), abs(K@S4[i][a]@V-S4[i][a]@V).max())
print("A1 pseudospin formulas, single spin -> triplet (K=1): max error %.1e"%err)
def h(J):   # -1/2 P T^2 P with K=2 on range T P, computed from the full 256-dim matrices
    T=sum(J[i][j]*sum(np.kron(S4[i][a],S4[j][a]) for a in range(3)) for i in range(4) for j in range(4) if J[i][j])
    W=np.kron(V,V); KK=np.kron(K,np.eye(16))+np.kron(np.eye(16),K); TW=T@W
    assert abs(W.conj().T@TW).max()<1e-12 and abs(KK@TW-2*TW).max()<1e-12
    return -0.5*TW.conj().T@TW
def J(d):
    M=np.zeros((4,4)); 
    for (i,j),x in d.items(): M[i-1,j-1]=x
    return M
r12=np.sqrt(12); kr=np.kron
JZ=J({(1,1):r12,(2,2):r12}); JX=J({(1,3):2,(1,4):-2,(3,1):2,(4,1):-2}); JAF=J({(1,1):4,(1,2):2,(2,1):2,(1,3):4,(3,1):4}); Jbad=J({(1,1):2,(3,3):2,(4,4):2,(3,4):-2,(4,3):-2})
tZ=-kr(Zp,Zp)+.5*(kr(Zp,I)+kr(I,Zp))-2.5*np.eye(4); tX=-kr(Xp,Xp)+.5*(kr(Zp,I)+kr(I,Zp))-2*np.eye(4)
print("A2 Z-link error %.1e   X-link: signed form %.1e, antiferromagnetic form (4,2,2,4,4) %.1e"%(abs(h(JZ)-tZ).max(),abs(h(JX)-tX).max(),abs(h(JAF)-tX).max())); J5=JAF.copy(); J5[0,1]=J5[1,0]=0; print("   control (antiferromagnetic form without the two bonds of strength 2): error %.3f, must be nonzero"%abs(h(J5)-tX+np.trace(tX-h(J5))/4*np.eye(4)).max())
hb=h(Jbad); print("   control (S1.S1'+Q.Q' instead of S1.Q'+Q.S1'): ZZ' coefficient %.4f, must be nonzero"%(np.trace(hb@kr(Zp,Zp)).real/4))
# A3 exact star coefficient. frame of the text: K0=2r2-2(X+Z), K1=2r2-2X on the gauge qubit, r2=sqrt2
class Q:
    __slots__=("a","b")
    def __init__(s,a,b=0): s.a=F(a); s.b=F(b)
    def __add__(s,o): return Q(s.a+o.a,s.b+o.b)
    def __sub__(s,o): return Q(s.a-o.a,s.b-o.b)
    def __mul__(s,o): return Q(s.a*o.a+2*s.b*o.b,s.a*o.b+s.b*o.a)
    def inv(s): d=s.a**2-2*s.b**2; return Q(s.a/d,-s.b/d)
    def zero(s): return s.a==0 and s.b==0
    def f(s): return float(s.a)+float(s.b)*2**.5
def solve(M,b):
    n=len(b); M=[r[:]+[x] for r,x in zip(M,b)]
    for c in range(n):
        p=next(r for r in range(c,n) if not M[r][c].zero()); M[c],M[p]=M[p],M[c]; q=M[c][c].inv(); M[c]=[x*q for x in M[c]]
        for r in range(n):
            if r!=c and not M[r][c].zero(): f=M[r][c]; M[r]=[x-f*y for x,y in zip(M[r],M[c])]
    return [r[n] for r in M]
K0=[[Q(-2,2),Q(-2)],[Q(-2),Q(2,2)]]; K1=[[Q(0,2),Q(-2)],[Q(-2),Q(0,2)]]
def big(fl):
    M=[[Q(0) for _ in range(16)] for _ in range(16)]
    for x in range(16):
        for c in range(4):
            k=K1 if fl[c] else K0; b=(x>>c)&1
            for d in (0,1): y=(x&~(1<<c))|(d<<c); M[y][x]=M[y][x]+k[d][b]
    return M
g=[Q(1),Q(-1,1)]  # unnormalised ground state of -(X+Z): (1, sqrt2-1)
G=[Q(1)]*16
for x in range(16):
    for c in range(4): G[x]=G[x]*g[(x>>c)&1]
nrm=sum((y*y for y in G),Q(0)); cache={}
links=[(0,1),(1,2),(2,3),(3,0)]; tot=Q(0)
for o in itertools.permutations(range(4)):
    fl=[0]*4; vec=G
    for l in o[:3]:
        for c in links[l]: fl[c]^=1
        key=(o[:o.index(l)+1]); 
        if key not in cache: cache[key]=solve(big(fl),vec)
        vec=cache[key]
    tot=tot+sum((x*y for x,y in zip(G,vec)),Q(0))
c=tot*nrm.inv(); print("A3 exact c = %s + (%s) sqrt2 = %.10f > 0"%(c.a,c.b,c.f()))
# second-order constant of one link, for the record: -s^2 <g g|(K1+K1')^-1|g g>
