# Lemma 2.1, program A: characteristic polynomials of the plaquette blocks, exact arithmetic over Q(i)[s] (Faddeev-LeVerrier), standard library only
from fractions import Fraction as F
class P:  # polynomial in s with Gaussian rational coefficients: dict power -> (re,im)
    __slots__=("c",)
    def __init__(self,c=None): self.c={k:v for k,v in (c or {}).items() if v!=(0,0)}
    def __add__(a,b):
        c=dict(a.c)
        for k,(x,y) in b.c.items(): u,v=c.get(k,(F(0),F(0))); c[k]=(u+x,v+y)
        return P(c)
    def __mul__(a,b):
        c={}
        for k,(x,y) in a.c.items():
            for m,(z,w) in b.c.items(): u,v=c.get(k+m,(F(0),F(0))); c[k+m]=(u+x*z-y*w,v+x*w+y*z)
        return P(c)
    def conj(a): return P({k:(x,-y) for k,(x,y) in a.c.items()})
    def scal(a,q): return P({k:(x*q,y*q) for k,(x,y) in a.c.items()})
    def real(a): assert all(y==0 for x,y in a.c.values()); return {k:x for k,(x,y) in sorted(a.c.items())}
K=lambda x,y=0: P({0:(F(x),F(y))})
S=P({1:(F(1),F(0))}); ZERO=P()
def mul(A,B):
    n=len(A); R=[[ZERO]*n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            if A[i][k].c:
                for j in range(n):
                    if B[k][j].c: R[i][j]=R[i][j]+A[i][k]*B[k][j]
    return R
def add(A,B): return [[a+b for a,b in zip(r,q)] for r,q in zip(A,B)]
def dag(A): n=len(A); return [[A[j][i].conj() for j in range(n)] for i in range(n)]
tx=[[K(0),K(1)],[K(1),K(0)]]; ty=[[K(0),K(0,-1)],[K(0,1),K(0)]]; tz=[[K(1),K(0)],[K(0),K(-1)]]; one=[[K(1),K(0)],[K(0),K(1)]]
h=F(1,2); lc=lambda *t:[[sum((M[i][j]*c for c,M in t),ZERO) for j in range(2)] for i in range(2)]
Mx=lc((K(h),tz),(K(0,-h),tx)); My=lc((K(h),tz),(K(0,-h),ty))
def patch(nx,ny,st,ps,sub=None):
    N=nx*ny; ix=lambda x,y:x+nx*y; Z=lambda:[[ZERO]*(2*N) for _ in range(2*N)]
    def put(A,i,j,B,c=K(1)):
        for a in range(2):
            for b in range(2): A[2*i+a][2*j+b]=A[2*i+a][2*j+b]+B[a][b]*c
    def bond(b,M=None):
        x,y,d=b; A=Z(); i=ix(x,y); j=ix(x+(d==0),y+(d==1)); v=st.get(b,K(1)); MM=(Mx if d==0 else My) if M is None else M
        put(A,j,i,MM,v); put(A,i,j,dag(MM),v); return A
    T=Z()
    for px,py in ps:
        for (x,y) in ((px,py),(px+1,py),(px,py+1),(px+1,py+1)): put(T,ix(x,y),ix(x,y),one,K(h))
        X=[(px,py,0),(px,py+1,0)]; Y=[(px,py,1),(px+1,py,1)]
        for b in X+Y: T=add(T,[[e.scal(h) for e in r] for r in bond(b,one)])
        for a in X:
            for b in Y: A,B=bond(a),bond(b); T=add(T,add(mul(A,B),mul(B,A)))
    if sub:
        x,y,d=sub; M=Mx if d==0 else My; w=K(-1)+S*S; put(T,ix(x+(d==0),y+(d==1)),ix(x+(d==0),y+(d==1)),mul(M,dag(M)),w); put(T,ix(x,y),ix(x,y),mul(dag(M),M),w)
    return T
def charpoly(A):  # coefficients c[k] of lambda^(n-k)
    n=len(A); M=[[ZERO]*n for _ in range(n)]; c=[K(1)]
    I=[[K(int(i==j)) for j in range(n)] for i in range(n)]
    for k in range(1,n+1):
        M=add(mul(A,M),[[I[i][j]*c[-1] for j in range(n)] for i in range(n)])
        AM=mul(A,M); t=ZERO
        for i in range(n): t=t+AM[i][i]
        c.append(t.scal(F(-1,k)))
    return [x.real() for x in c]
def show(name,c):
    print(name)
    for k,x in enumerate(c): print("   lambda^%d :"%(len(c)-1-k)," + ".join("(%s) s^%d"%(v,p) for p,v in x.items()) or "0")
if __name__=="__main__":
    show("flux 0 plaquette",charpoly(patch(2,2,{},[(0,0)])))
    show("flux pi plaquette",charpoly(patch(2,2,{(0,0,0):K(-1)},[(0,0)])))
    show("moving vortex, two plaquettes",charpoly(patch(3,2,{(0,0,1):K(-1),(1,0,1):S},[(0,0),(1,0)],(1,0,1))))
    # comparison with the paper: coefficients as {power of s: value}
    f=lambda *t:[{k:v for k,v in enumerate(x) if v} for x in t]
    z=[0]; ok=charpoly(patch(2,2,{},[(0,0)]))==f([1],[-4],[4],z,z,z,z,z,z)
    ok&=charpoly(patch(2,2,{(0,0,0):K(-1)},[(0,0)]))==f([1],[-4],[2],[8],[-8],z,z,z,z)
    e=lambda a,b=0,c=0:[a,0,b,0,c]
    ok&=charpoly(patch(3,2,{(0,0,1):K(-1),(1,0,1):S},[(0,0),(1,0)],(1,0,1)))==f([1],e(-6,-2),e(11,8,1),e(-1,-5,-2),e(-17,-15,-2),e(16,22,6),e(-4,-8,-3),z,z,z,z,z,z)
    print("RESULT blocks_a:","ALL EQUAL" if ok else "MISMATCH")
