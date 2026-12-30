# Lemma 2.1 and identity (2.3), program B, written separately from blocks_a.py. Majorana (real) basis, h = i*A with A real antisymmetric,
# h^2 = A^T A real symmetric with rational entries. Standard library only.
from fractions import Fraction as F
import random
Z=[[0,1],[-1,0]]                                   # tau_z = i*Z
# tau_x -> diag(1,-1), tau_y -> [[0,-1],[-1,0]] ; -i tau_d /2 = i * (-tau_d/2)
AX=[[F(-1,2),F(1,2)],[F(-1,2),F(1,2)]]; AY=[[F(0),F(1)],[F(0),F(0)]]
def matA(sites,bonds,m=1):                         # sites: list; bonds: dict (r,d)->(r2,strength)
    ix={r:k for k,r in enumerate(sites)}; n=2*len(sites); A=[[F(0)]*n for _ in range(n)]
    def put(i,j,B,c):
        for a in range(2):
            for b in range(2): A[2*i+a][2*j+b]+=B[a][b]*c
    for r in sites: put(ix[r],ix[r],Z,F(m))
    for (r,d),(q,s) in bonds.items():
        M=AX if d==0 else AY; put(ix[q],ix[r],M,s); put(ix[r],ix[q],[[-M[0][0],-M[1][0]],[-M[0][1],-M[1][1]]],s)
    return A
def gram(A): n=len(A); return [[sum((A[k][i]*A[k][j] for k in range(n) if A[k][i]!=0),F(0)) for j in range(n)] for i in range(n)]
def det(M):
    M=[r[:] for r in M]; n=len(M); d=F(1)
    for i in range(n):
        p=next((k for k in range(i,n) if M[k][i]!=0),None)
        if p is None: return F(0)
        if p!=i: M[i],M[p]=M[p],M[i]; d=-d
        d*=M[i][i]
        for k in range(i+1,n):
            if M[k][i]!=0:
                f=M[k][i]/M[i][i]; M[k]=[x-f*y for x,y in zip(M[k],M[i])]
    return d
def inertia(M):                                    # exact symmetric elimination (diagonal or 2x2 pivots)
    M=[r[:] for r in M]; pos=neg=0
    while M:
        n=len(M); p=next((k for k in range(n) if M[k][k]!=0),None)
        if p is None:
            q=next(((i,j) for i in range(n) for j in range(n) if M[i][j]!=0),None)
            if q is None: return pos,neg,n
            i,j=q; M[i]=[x+y for x,y in zip(M[i],M[j])]
            for r in M: r[i]+=r[j]
            p=i
        d=M[p][p]; pos+=d>0; neg+=d<0
        M=[[M[i][j]-M[i][p]*M[p][j]/d for j in range(n) if j!=p] for i in range(n) if i!=p]
    return pos,neg,0
# block of a plaquette from the definition: h_p = sum over pairs {X_b,Y_b'} + 1/2 sum_b {b,Z} + 1/2
def anti(A,B):                                     # {iA,iB} = -(AB+BA)
    n=len(A); return [[-sum((A[i][k]*B[k][j]+B[i][k]*A[k][j] for k in range(n)),F(0)) for j in range(n)] for i in range(n)]
def add(A,B,c=F(1)): return [[x+c*y for x,y in zip(r,q)] for r,q in zip(A,B)]
def plaq(sites,bonds,p,site_nb):
    x,y=p; c=[(x,y),site_nb((x,y),0),site_nb((x,y),1)]; c.append(site_nb(c[1],1))
    one={}; B=lambda r,d: matA(sites,{(r,d):bonds[(r,d)]},0)
    bx=[B(c[0],0),B(c[2],0)]; by=[B(c[0],1),B(c[1],1)]
    ZZ=matA(sites,{},1); T=[[F(0)]*(2*len(sites)) for _ in range(2*len(sites))]
    for r in c: k=sites.index(r); T[2*k][2*k]+=F(1,2); T[2*k+1][2*k+1]+=F(1,2)
    for b in bx+by: T=add(T,anti(b,ZZ),F(1,2))
    for a in bx:
        for b in by: T=add(T,anti(a,b))
    return T
if __name__=="__main__":
    random.seed(5); ok=True
    # 1. identity h^2 - 1 = sum_p h_p - sum_b (1-s_b^2) P_b on a 3x4 torus, arbitrary rational strengths
    L1,L2=3,4; S=[(x,y) for x in range(L1) for y in range(L2)]; nb=lambda r,d:((r[0]+(d==0))%L1,(r[1]+(d==1))%L2)
    for t in range(3):
        bonds={(r,d):(nb(r,d),F(random.choice([1,-1])) if t<2 else F(random.randint(-9,9),7)) for r in S for d in (0,1)}
        G=gram(matA(S,bonds)); n=2*len(S); D=[[G[i][j]-(i==j) for j in range(n)] for i in range(n)]
        for r in S: D=add(D,plaq(S,bonds,r,nb),F(-1))
        for (r,d),(q,s) in bonds.items(): P=gram(matA(S,{(r,d):(q,F(1))},0)); D=add(D,P,1-s*s)
        z=all(v==0 for r in D for v in r); ok&=z; print("identity on the 3x4 torus, sample",t,":",z)
    # 2. blocks
    nbp=lambda r,d:(r[0]+(d==0),r[1]+(d==1))
    S4=[(0,0),(1,0),(0,1),(1,1)]; b4={((0,0),0):((1,0),F(1)),((0,1),0):((1,1),F(1)),((0,0),1):((0,1),F(1)),((1,0),1):((1,1),F(1))}
    h0=plaq(S4,b4,(0,0),nbp); b5=dict(b4); b5[((1,0),1)]=((1,1),F(-1)); h1=plaq(S4,b5,(0,0),nbp)
    chk=lambda M,f,n:all(det([[F(l)*(i==j)-M[i][j] for j in range(n)] for i in range(n)])==f(l) for l in range(-n,n+1))
    a=chk(h0,lambda l:l**6*(l-2)**2,8); b=chk(h1,lambda l:l**4*(l-2)**2*(l*l-2),8); ok&=a&b
    print("charpoly flux 0 = l^6 (l-2)^2:",a,"; flux pi = l^4 (l-2)^2 (l^2-2):",b,"; inertia (+,-,0):",inertia(h0),inertia(h1))
    S6=[(x,y) for y in range(2) for x in range(3)]
    def mov(s,base=-1):
        bb={}
        for r in S6:
            for d in (0,1):
                q=nbp(r,d)
                if q in S6: bb[(r,d)]=(q,F(1))
        bb[((0,0),1)]=((0,1),F(base)); bb[((1,0),1)]=((1,1),F(s))
        T=add(plaq(S6,bb,(0,0),nbp),plaq(S6,bb,(1,0),nbp)); P=gram(matA(S6,{((1,0),1):((1,1),F(1))},0)); return add(T,P,-(1-F(s)**2))
    def q(l,t): return l**6-(6+2*t)*l**5+(11+8*t+t*t)*l**4-(1+5*t+2*t*t)*l**3-(17+15*t+2*t*t)*l**2+(16+22*t+6*t*t)*l-(4+8*t+3*t*t)
    good=True; ine=set()
    for k in range(0,29):                          # entries are of degree <= 2 in s, so the polynomial has degree <= 24 in s
        s=F(k-14,7); M=mov(s); ine.add(inertia(M))
        for l in range(-6,7): good&=det([[F(l)*(i==j)-M[i][j] for j in range(12)] for i in range(12)])==F(l)**6*q(F(l),s*s)
    ok&=good; print("moving block: charpoly = l^6 q(l,s^2) on 29 x 13 points (degree <= 24 in s, 12 in l):",good,"; inertias met:",ine)
    ok&=ine=={(5,1,6)}
    # the other direction of motion: active x bond ((0,1),0) between plaquettes (0,0) and (0,1) on a 2 x 3 patch
    S6b=[(x,y) for y in range(3) for x in range(2)]; good2=True
    for k in range(0,29):
        s=F(k-14,7); bb={(r,d):(nbp(r,d),F(1)) for r in S6b for d in (0,1) if nbp(r,d) in S6b}; bb[((0,0),0)]=((1,0),F(-1)); bb[((0,1),0)]=((1,1),s)
        T=add(plaq(S6b,bb,(0,0),nbp),plaq(S6b,bb,(0,1),nbp)); M=add(T,gram(matA(S6b,{((0,1),0):((1,1),F(1))},0)),-(1-s*s))
        for l in range(-6,7): good2&=det([[F(l)*(i==j)-M[i][j] for j in range(12)] for i in range(12)])==F(l)**6*q(F(l),s*s)
    ok&=good2; print("the same polynomial for the other direction of motion:",good2)
    print("control, no vortex in the pair (both signs +): inertia at s=1/2:",inertia(mov(F(1,2),1)))
    print("RESULT blocks_b:", "ALL EQUAL" if ok else "MISMATCH")
