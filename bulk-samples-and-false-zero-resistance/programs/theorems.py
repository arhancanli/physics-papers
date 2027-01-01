# Second program, nothing imported from the others. Part A: exact fractions. Part B: trilinear finite elements (not the finite-volume network) for the stored designs. Part C: decay bound.
import numpy as np, itertools, random, sys, os, glob, resource
from fractions import Fraction as Fr
random.seed(3); ok=True; SIGN=1 if '--damage' in sys.argv else -1   # --damage: a wrong formula, which has to be refused
def say(name,good): global ok; ok&=bool(good); print(("PASS " if good else "FAIL ")+name,flush=True)
def solve(A,B):   # exact elimination
    n=len(A); M=[list(r)+list(b) for r,b in zip(A,B)]
    for c in range(n):
        p=next(r for r in range(c,n) if M[r][c]!=0); M[c],M[p]=M[p],M[c]; q=M[c][c]; M[c]=[v/q for v in M[c]]
        for r in range(n):
            if r!=c and M[r][c]!=0: f=M[r][c]; M[r]=[a-f*b for a,b in zip(M[r],M[c])]
    return [r[n:] for r in M]
def green(K):   # node 0 grounded
    n=len(K); A=[[(sum(K[i]) if i==j else -K[i][j]) for j in range(1,n)] for i in range(1,n)]; X=solve(A,[[Fr(int(i==j)) for j in range(n-1)] for i in range(n-1)]); return [[Fr(0)]*n]+[[Fr(0)]+r for r in X]
def rd(G,i,j,k,l): return G[k][i]-G[k][j]-G[l][i]+G[l][j]   # V_k-V_l for unit current i->j
def conn(E,n):
    s={0}; 
    while True:
        t=s|{b for a,b in E if a in s}|{a for a,b in E if b in s}
        if t==s: return len(s)==n
        s=t
def trees(K):
    E=list(itertools.combinations(range(4),2)); return sum(K[a[0]][a[1]]*K[b[0]][b[1]]*K[c[0]][c[1]] for a,b,c in itertools.combinations(E,3) if conn((a,b,c),4))
P=list(itertools.combinations(range(4),2)); good=True
def mat(n,E,f):
    K=[[Fr(0)]*n for _ in range(n)]
    for (i,j) in E: K[i][j]=K[j][i]=f(i,j)
    return K
for _ in range(300):
    E=[e for e in P if random.random()<.75]
    if not conn(E,4): continue
    K=mat(4,E,lambda i,j:Fr(random.randint(1,50),random.randint(1,50))); good&=rd(green(K),0,1,2,3)==(K[0][2]*K[1][3]+SIGN*K[0][3]*K[1][2])/trees(K)
say("A1 reading = (K13 K24 - K14 K23)/sum over trees, 300 networks",good)
good=True; cnt=[0,0]; names=[]
for m in range(64):
    E=[P[a] for a in range(6) if m>>a&1]
    if not conn(E,4): continue
    br=lambda e:e in E and not conn([x for x in E if x!=e],4); safe=(br((0,2)) and br((1,3))) or (br((0,3)) and br((1,2))); cnt[safe]+=1; v=[]
    for w in itertools.product((Fr(1),Fr(1,40),Fr(1,1600)),repeat=len(E)):
        K=mat(4,E,lambda i,j:w[E.index((i,j))]); v.append(abs(K[0][2]*K[1][3]-K[0][3]*K[1][2])/trees(K))
    good&=(min(v)>=1) if safe else (min(v)<Fr(1,10))
    if safe: names.append("+".join("%d%d"%(a+1,b+1) for a,b in E))
say("A2 all %d connected graphs on four electrodes: bounded below exactly for the %d with the two bridges: %s"%(sum(cnt),cnt[1]," ".join(names)),good)
good=True
for n in (4,5,6,7):
    G=green(mat(n,list(itertools.combinations(range(n),2)),lambda i,j:Fr(1,7))); good&=all(rd(G,*q)==0 for q in itertools.permutations(range(n),4))
say("A3 equal wires between all pairs, n=4..7: every reading exactly zero",good)
G=green(mat(5,list(itertools.combinations(range(5),2)),lambda i,j:Fr(1,7) if (i,j)!=(0,1) else Fr(1,6))); say("A3 control: one wire different gives a reading that is not zero",any(rd(G,*q)!=0 for q in itertools.permutations(range(5),4)))
good=True
for n in (4,5,6):   # any pattern D: R_ij=2/(nt)+D_ij must be the resistances of a network with positive links when t is small
    D=mat(n,list(itertools.combinations(range(n),2)),lambda i,j:Fr(random.randint(-9,9))); t=Fr(1,2000); R=[[(Fr(2)/(n*t)+D[i][j]) if i!=j else Fr(0) for j in range(n)] for i in range(n)]
    g=[[(R[i][0]+R[j][0]-R[i][j])/2 for j in range(1,n)] for i in range(1,n)]; L=solve(g,[[Fr(int(i==j)) for j in range(n-1)] for i in range(n-1)]); pos=all(L[i][j]<0 for i in range(n-1) for j in range(n-1) if i!=j) and all(sum(r)>0 for r in L)
    K=[[Fr(0)]*n for _ in range(n)]
    for i in range(1,n):
        K[0][i]=K[i][0]=sum(L[i-1])
        for j in range(1,n):
            if i!=j: K[i][j]=-L[i-1][j-1]
    Gx=green(K); good&=pos and all(rd(Gx,i,j,k,l)==(D[i][l]+D[j][k]-D[i][k]-D[j][l])/2 for i,j,k,l in itertools.permutations(range(n),4))
say("A4 any pattern of readings (also negative) from a network with positive links, n=4..6",good)
q=3; M=[[Fr(random.randint(-5,5)) for _ in range(q)] for _ in range(q)]; M=[[M[i][j]+M[j][i] for j in range(q)] for i in range(q)]; rm=[sum(r)/q for r in M]; tot=sum(rm)/q; Gt=[[M[i][j]-rm[i]-rm[j]+tot for j in range(q)] for i in range(q)]; g2=sum(v*v for r in Gt for v in r)/q**2
w=[[Fr(1,3),Fr(2,3)],[Fr(1,2),Fr(1,2)],[Fr(1,5),Fr(4,5)],[Fr(3,7),Fr(4,7)]]; s1=s2=Fr(0); bad=Fr(0)
for a in itertools.product(range(q),repeat=8):
    h=lambda i,k:sum(w[i][x]*w[k][y]*M[a[2*i+x]][a[2*k+y]] for x in (0,1) for y in (0,1)); r=h(0,2)-h(1,2)-h(0,3)+h(1,3); s1+=r; s2+=r*r
N=[sum(x*x for x in r) for r in w]; say("A5 random arms: mean 0 and mean square g^2(|w1|^2+|w2|^2)(|w3|^2+|w4|^2), all 6561 cases",s1==0 and s2/q**8==g2*(N[0]+N[1])*(N[2]+N[3])); say("A5 control: with |w|^2 replaced by 1/4 it fails",s2/q**8!=g2/4)
# Part C: largest eigenvalue of f -> integral f(y)/(4 pi |x-y|) against 4a^2/pi^2 (a = radius of the ball of equal volume)
def lam(mask,h):
    X=np.argwhere(mask)*h; d=np.sqrt(((X[:,None]-X[None])**2).sum(-1)); np.fill_diagonal(d,1); A=h**3/(4*np.pi*d); np.fill_diagonal(A,h*h*2.3800774/(4*np.pi)); v=np.ones(len(X))
    for _ in range(60): v=A@v; z=np.linalg.norm(v); v/=z
    return z/(4/np.pi**2*(len(X)*h**3*3/(4*np.pi))**(2/3))
I=np.stack(np.meshgrid(*[np.arange(13)]*3,indexing='ij'),-1)-6.; r=np.linalg.norm(I,axis=-1); rc=np.linalg.norm(I[...,:2],axis=-1)
o=[("ball",lam(r<6.4,1.)),("cube",lam(np.ones((11,11,11),bool),1.)),("rod 4x4x40",lam(np.ones((4,4,40),bool),1.)),("plate 20x20x3",lam(np.ones((20,20,3),bool),1.)),("ring",lam((rc>3.5)&(rc<6.4)&(abs(I[...,2])<1.6),1.))]
say("C largest decay time over the bound: "+", ".join("%s %.3f"%t for t in o),all(t[1]<1.01 for t in o) and o[0][1]>.97)
# Part B
import scipy.sparse as sp, scipy.sparse.linalg as sl
g1=1/3**.5; Ke=np.zeros((8,8)); nodes=list(itertools.product((0,1),repeat=3))
for p in itertools.product((-g1,g1),repeat=3):
    dN=np.array([[ (2*a[d]-1)/2*np.prod([(1+(2*a[e]-1)*p[e])/2 for e in range(3) if e!=d]) for d in range(3)] for a in nodes]); Ke+=dN@dN.T   # reference cube of side 2; stiffness scales with h/2
Ke*=.5
POS={'square4':((1,1,1),[(0,0,1),(1,0,1),(1,1,1),(0,1,1)]),'line4':((3,1,1),[(.5,.5,1),(1,.5,1),(2,.5,1),(2.5,.5,1)]),'top5':((1,1,1),[(0,0,1),(1,0,1),(1,1,1),(0,1,1),(.5,.5,0)]),'face6':((1,1,1),[(0,.5,.5),(1,.5,.5),(.5,0,.5),(.5,1,.5),(.5,.5,0),(.5,.5,1)]),'corner8':((1,1,1),list(itertools.product((0,1),repeat=3)))}
def fem(x,Ls,mf,f,pts,J=False):
    Nb=[round(a*mf) for a in Ls]; N=[a*f for a in Nb]; h=1/(mf*f); v=lambda i,j,k:(i*(N[1]+1)+j)*(N[2]+1)+k; I,Jy,K=[a.ravel() for a in np.meshgrid(*[np.arange(a) for a in N],indexing='ij')]; b=(I//f*Nb[1]+Jy//f)*Nb[2]+K//f
    con=np.stack([v(I+a[0],Jy+a[1],K+a[2]) for a in nodes],1); sg=np.exp(-x)[b]; nv=(N[0]+1)*(N[1]+1)*(N[2]+1); A=sp.coo_matrix(((sg[:,None,None]*h*Ke[None]).ravel(),(np.repeat(con,8,1).ravel(),np.tile(con,(1,8)).ravel())),shape=(nv,nv)).tocsr(); S=np.zeros((nv,len(pts)))
    for c,p in enumerate(pts): S[v(*[round(p[d]*mf*f) for d in range(3)]),c]=1
    S-=1/nv; d=sp.diags(1/A.diagonal()); U=np.stack([sl.cg(A,S[:,c],rtol=1e-10,M=d,maxiter=9000)[0] for c in range(len(pts))],1); G=S.T@U
    if not J: return G,None
    ue=U[con]; n=len(pts); return G,np.stack([np.bincount(b,sg*h*np.einsum('ca,ab,cb->c',ue[:,:,i],Ke,ue[:,:,j]),len(x)) for i in range(n) for j in range(n)]).reshape(n,n,-1)
def allr(G):
    n=len(G); return max(abs(rd(G,*q)) for q in itertools.permutations(range(n),4))
def rows(n): return [(0,1,k,l) for k,l in itertools.combinations(range(2,n),2)]+[(0,2,1,k) for k in range(3,n)]+[(i,j,k,l) for i,j,k,l in itertools.combinations(range(n),4)]+[(i,k,j,l) for i,j,k,l in itertools.combinations(range(n),4)]
for name,mf in [a.split(',') for a in sys.argv[1:] if ',' in a]:
    mf=int(mf); fn=__import__('os').path.dirname(__import__('os').path.abspath(__file__))+("/patterns/design_%s_%d_1_0.txt"%(name,mf)); x=np.loadtxt(fn); Ls,pts=POS[name]; u=allr(fem(0*x,Ls,mf,1,pts)[0]); out=[]
    for f in (1,2): out.append("mesh x%d: %.4f"%(f,allr(fem(x,Ls,mf,f,pts)[0])/u))
    y=x.copy(); R=rows(len(pts))
    for it in range(7):   # retune in this discretisation (least change), then read off the contrast
        G,Jx=fem(y,Ls,mf,2,pts,True); r=np.array([rd(G,*q) for q in R]); JJ=np.stack([rd(Jx,*q) for q in R]); y=y-np.linalg.lstsq(JJ,r,rcond=1e-9)[0] if abs(r).max()>1e-9 else y
    G,_=fem(y,Ls,mf,2,pts); sh=np.random.default_rng(0).permutation(len(x)); e=allr(G)/u
    say("B %s blocks 1/%d: network C=%.2f; finite elements, largest reading/uniform value: %s; retuned: %.1e with C=%.2f; control, blocks shuffled: %.3f"%(name,mf,np.exp(x.max()-x.min()),", ".join(out),e,np.exp(y.max()-y.min()),allr(fem(x[sh],Ls,mf,1,pts)[0])/u),e<1e-6)
print("ALL PASSED" if ok else "SOMETHING FAILED","peak %.0f MB"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))

sys.exit(0 if ok else 1)
