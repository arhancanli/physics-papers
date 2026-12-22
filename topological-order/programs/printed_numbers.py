# The numbers printed in the paper: exact arithmetic in Q(sqrt2) for c, balanced links, counts, four-cell splittings with four and with eight links,
# spin of the lowest levels of two tetrahedra, one hexagon. Prints one line for each check; exit code 1 on failure.
import itertools,sys
from fractions import Fraction as F
import numpy as np
ok=True
def rep(n,t,x=''):
    global ok; ok&=bool(t); print(('PASS ' if t else 'FAIL ')+n,x)
class Q:                                   # a+b sqrt2
    __slots__='a','b'
    def __init__(s,a=0,b=0): s.a=F(a); s.b=F(b)
    def __add__(s,o): return Q(s.a+o.a,s.b+o.b)
    def __sub__(s,o): return Q(s.a-o.a,s.b-o.b)
    def __mul__(s,o): return Q(s.a*o.a+2*s.b*o.b,s.a*o.b+s.b*o.a)
    def inv(s): d=s.a*s.a-2*s.b*s.b; return Q(s.a/d,-s.b/d)
    def z(s): return s.a==0 and s.b==0
    def f(s): return float(s.a)+float(s.b)*2**.5
    def __repr__(s): return f'({s.a})+({s.b})sqrt2'
N=16
def mat(f): return [[f(i,j) for j in range(N)] for i in range(N)]
def one(op,c): # op 2x2 of Q on gauge qubit c
    return mat(lambda i,j: op[i>>c&1][j>>c&1] if (i^j)&~(1<<c)==0 else Q())
def add(A,B): return [[a+b for a,b in zip(r,s)] for r,s in zip(A,B)]
def mul(A,B): return [[sum((A[i][k]*B[k][j] for k in range(N) if not(A[i][k].z() or B[k][j].z())),Q()) for j in range(N)] for i in range(N)]
def inv(A):
    M=[r[:]+[Q(int(i==j)) for j in range(N)] for i,r in enumerate(A)]
    for c in range(N):
        p=next(r for r in range(c,N) if not M[r][c].z()); M[c],M[p]=M[p],M[c]; v=M[c][c].inv(); M[c]=[x*v for x in M[c]]
        for r in range(N):
            if r!=c and not M[r][c].z():
                t=M[r][c]; M[r]=[x-t*y for x,y in zip(M[r],M[c])]
    return [r[N:] for r in M]
once=[[Q(0,2),Q(-2)],[Q(-2),Q(0,2)]]; rest=[[Q(-2,2),Q(-2)],[Q(-2),Q(2,2)]]
def R(T):
    S=mat(lambda i,j:Q())
    for c in range(4): S=add(S,one(once if c in T else rest,c))
    return inv(S)
g=[[Q(F(1,2),F(1,4)),Q(0,F(1,4))],[Q(0,F(1,4)),Q(F(1,2),F(-1,4))]]
G=one(g,0)
for c in range(1,4): G=mul(G,one(g,c))
def val(*Ts):
    M=G
    for T in Ts: M=mul(M,R(T))
    return sum((M[i][i] for i in range(N)),Q())
a=val({0,1},{0,2},{0,3}); b=val({0,1},{0,2},{2,3}); o=val({0,1},{0,1,2,3},{0,3})
c=(a+b+o)*Q(8); rep('c exact',c.a==0 and c.b==F(3881,2048),f'path A {a} path B {b} opposite {o}; c={c} = {c.f():.10f}')
rep('9/16*9/8 c >= 3/5 c >= 1.6',81/128>=.6 and .6*c.f()>=1.6,f'{81/128:.6f} c = {81/128*c.f():.5f}, 0.6 c = {.6*c.f():.5f}')
X=np.array([[0,1],[1,0.]]);Z=np.diag([1.,-1]);I=np.eye(2);k=np.kron
# tetrahedra from scratch
sp=[X/2,np.array([[0,-1j],[1j,0]])/2,Z/2]
def S(i,a,n=4):
    M=np.eye(1)
    for j in range(n): M=k(M,sp[a] if j==i else I)
    return M
SS=lambda i,j: sum((S(i,a)@S(j,a)).real for a in range(3))
K=1.5*np.eye(16)+sum(SS(i,j) for i in range(4) for j in range(i)); w,v=np.linalg.eigh(K); s0=v[:,w<.5]
rep('levels 0,1,3 with multiplicities 2,9,5',[int(np.sum(abs(w-x)<1e-9)) for x in (0,1,3)]==[2,9,5])
W=s0.T@(2*SS(0,1)+.5*np.eye(16))@s0; e,q=np.linalg.eigh(W); s0=s0@q[:,::-1]
Zp=s0.T@(2*SS(0,1)+.5*np.eye(16))@s0; Xp=s0.T@(2/3**.5*(SS(0,2)-SS(0,3)))@s0
if Xp[0,1]<0: s0[:,1]*=-1; Xp=s0.T@(2/3**.5*(SS(0,2)-SS(0,3)))@s0
rep('pseudospin',np.allclose(Zp,Z) and np.allclose(Xp,X))
def h2(J): # -1/2 P T^2 P by (2.2), from explicit one-tetrahedron tensors
    T=np.array([[[[s0.T@S(i,a)@S(j,b)@s0 for b in range(3)] for a in range(3)] for j in range(4)] for i in range(4)])
    return -.5*np.einsum('ij,kl,ikabxy,jlabzw->xzyw',J,J,T,T).reshape(4,4)
u=np.array([[0,1],[3**.5/2,-.5],[-3**.5/2,-.5]]);E=np.array([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])/2
r=np.random.default_rng(5)
for t in range(3):
    M=r.normal(size=(2,2)); C=8/3*abs(u@M@u.T).max()+.1; j=np.zeros((4,4)); j[1:,1:]=np.sqrt(C-8/3*u@M@u.T)*r.choice([-1,1],(3,3)); J=E.T@j@E; J-=J.min()
    want=-1.5*C*np.eye(4)+sum(M[x,y]*k([X,Z][x],[X,Z][y]) for x in range(2) for y in range(2))
    rep(f'balanced link, random M, min J={J.min():.3f}',np.allclose(h2(J),want))
JZ=np.zeros((4,4));JZ[0,0]=JZ[1,1]=12**.5;JX=np.zeros((4,4));JX[0,0]=JX[0,2]=JX[2,0]=4;JX[0,1]=JX[1,0]=2
rep('Z-link',np.allclose(h2(JZ),-k(Z,Z)+(k(Z,I)+k(I,Z))/2-2.5*np.eye(4))); rep('X-link',np.allclose(h2(JX),-k(X,X)+(k(Z,I)+k(I,Z))/2-2*np.eye(4)))
rep('bond counts',(4*6+2*5+2*2,2*5+2*2)==(38,14))
rep('string counts',46656+45504+7104+64==99328 and 45504+7104+64==52672 and 46656+2*52672-1+2==152001)
rep('spin counts',4*(3+52672+7597908)==30602332 and 4*(3+52672+1770149)==7291296)
rep('orders 7m+1',[7*m+1 for m in (2,4,12)]==[15,29,85])
# two tetrahedra, X-link, finite lambda: spin of the lowest levels (Lemma 6.2(c))
P8=[[S(i,a,8) for a in range(3)] for i in range(8)]; dt=lambda i,j: sum((P8[i][a]@P8[j][a]).real for a in range(3))
H0=3*np.eye(256)+sum(dt(o+i,o+j) for o in (0,4) for i in range(4) for j in range(i)); TX=sum(JX[i,j]*dt(i,4+j) for i in range(4) for j in range(4) if JX[i,j])
S2=6*np.eye(256)+2*sum(dt(i,j) for i in range(8) for j in range(i))
for lam,want in ((.05,.919),(.02,.970)):
    w,v=np.linalg.eigh(H0+lam*TX+1e-9*S2); sp2=np.einsum('ij,ij->j',v,S2@v); w=w-w[0]; hi=w[sp2>.5].min()
    rep(f'two tetrahedra lambda={lam}',int(np.sum(w<.5))==4 and abs(sp2[:4]).max()<1e-8 and abs(hi-want)<6e-4,f'levels within 1/2: {int(np.sum(w<.5))}, first S>0 level at {hi:.4f}')
# four cells around an X-type square, qubit 4*cell+tetrahedron-1; wiring from the table: (right,up,left,down) for even, odd cells
import scipy.sparse as ss, scipy.sparse.linalg as sl
XT={0:(1,3,4,2),1:(2,1,3,4)}; ZT={0:(3,1,2,4),1:(4,3,1,2)}; cells=[(0,0),(1,0),(1,1),(0,1)]; idx=np.arange(1<<16)
def bits(m): return 1-2*(np.bitwise_count(idx&m)%2).astype(float)
def Xs(m): return ss.csr_matrix((np.ones(1<<16),(idx,idx^m)),shape=(1<<16,1<<16))
def Zs(m): return ss.diags(bits(m)).tocsr()
site=lambda c,t: 1<<(4*cells.index(c)+t-1)
inner=ss.csr_matrix((1<<16,1<<16))
for ce in cells:
    inner=inner-Xs(site(ce,1)|site(ce,2))-Xs(site(ce,3)|site(ce,4))-Zs(site(ce,1)|site(ce,3))-Zs(site(ce,2)|site(ce,4))
outX=outZ=ss.csr_matrix((1<<16,1<<16))
for a1,b1,d in (((0,0),(1,0),0),((0,1),(1,1),0),((0,0),(0,1),1),((1,0),(1,1),1)):
    pa,pb=sum(a1)%2,sum(b1)%2
    outX=outX-Xs(site(a1,XT[pa][d])|site(b1,XT[pb][d+2])); outZ=outZ-Zs(site(a1,ZT[pa][d])|site(b1,ZT[pb][d+2]))
# conserved: the product of the four X-link operators = W on A=1 (the product of X1X3 over the corners commutes with H only without Z-links)
Wsq=Xs(sum(site(ce,a)|site(ce,b) for ce,(a,b) in zip(cells,((1,3),(1,3),(2,4),(2,4)))))
for name,out,want in (('four X-links',outX,(5.048,5.285,5.341)),('all eight links',outX+outZ,(4.437,5.118,5.299))):
    got=[]
    for x in (.2,.1,.05):
        H=inner+x*out; assert abs(H@Wsq-Wsq@H).max()<1e-12
        e=[sl.eigsh(H-m*Wsq,k=1,which='SA',tol=1e-14,ncv=40,v0=np.random.default_rng(3).normal(size=1<<16))[0][0]+abs(m) for m in (.5,-.5)]; got.append((e[1]-e[0])/x**4)
    rep('splitting/s^4, '+name,all(abs(g-t)<6e-4 for g,t in zip(got,want)),' '.join(f'{g:.4f}' for g in got)+f'  2c={2*3881*2**.5/2048:.4f}')
phi=(1+5**.5)/2; rep('phi^2/(1+phi^2)',abs(phi**2/(1+phi**2)-.7236067977)<1e-9)
# honeycomb model, one hexagon: dimers 0..3 at x, x+e1, x+e2, x+e1+e2; black spins 0..3, white spins 4..7; real matrices since YY is real
def _hex():
    I2=np.eye(2); m={'x':np.array([[0,1.],[1,0]]),'y':np.array([[0,-1.],[1,0]]),'z':np.diag([1.,-1.])}   # 'y' is -i*sigma_y; two of them give -YY
    def o(d):
        a=np.eye(1)
        for k in range(8): a=np.kron(a,m[d[k]] if k in d else I2)
        return a
    D=[o({k:'z',k+4:'z'}) for k in range(4)]; K=sum(np.eye(256)-d for d in D)
    def V(ax,ay): return -ax*(o({0:'x',5:'x'})+o({2:'x',7:'x'}))+ay*(o({0:'y',6:'y'})+o({1:'y',7:'y'}))
    W=-o({0:'z',1:'x',5:'y',2:'y',6:'x',7:'z'})
    out=[]
    for ax,ay in ((1,1),(1,.7)):
        r=[]
        for l in (.2,.1,.05):
            H=K+l*V(ax,ay); assert abs(H@W-W@H).max()<1e-12
            e,u=np.linalg.eigh(H+1e3*(np.eye(256)-W)/2); f=np.linalg.eigvalsh(H+1e3*(np.eye(256)+W)/2); r.append(((f[0]-e[0])/l**4,max(np.ptp(e[:8]),np.ptp(f[:8])),e[8]-e[7]))
        out.append(r)
    return out
_h=_hex(); _x=[(4*r[2][0]-r[1][0])/3 for r in _h]
rep('honeycomb hexagon, splitting/lambda^4 0.12132 0.12407 0.12477, limit 1/8; ay=0.7 limit 0.06125',all(abs(a[0]-b)<6e-6 for a,b in zip(_h[0],(.12132,.12407,.12477))) and abs(_x[0]-.125)<1e-4 and abs(_x[1]-.06125)<1e-4 and all(t[1]<1e-9 and t[2]>1 for r in _h for t in r),' '.join(f'{t[0]:.5f}' for r in _h for t in r)+f'; limits {_x[0]:.5f} {_x[1]:.5f}')
rep('honeycomb constant 9/16*2/16=9/128; 8/128-8/64=-1/16',F(9,16)*F(2,16)==F(9,128) and F(8,128)-F(8,64)==F(-1,16))
print('RESULT','ALL PASS' if ok else 'FAILED'); sys.exit(not ok)
