# Test (not part of the proof): K - T >= 0 as a matrix on finite sets of configurations with exact fermionic signs,
# K = cost of the rule of Sections 3.1 and 3.2, written once more; also K - |T| must have a negative eigenvalue (the signs matter).
import math, random, sys
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
D4=((1,0),(-1,0),(0,1),(0,-1)); add=lambda p,e:(p[0]+e[0],p[1]+e[1]); nb=lambda p:[add(p,e) for e in D4]
RS=1/math.sqrt(5); vs=lambda p,q:max(1/math.hypot(p[0]-q[0],p[1]-q[1])-RS,0)
def D0(H,F,J,V):
    a=sum(1 for i,p in enumerate(H) for q in H[:i] if abs(p[0]-q[0])+abs(p[1]-q[1])==1)
    b=sum(1 for f in F for z in nb(f) if z not in F and z not in H)
    return J/2*(b-a),V*sum(vs(p,q) for i,p in enumerate(H) for q in H[:i])
def star(H,F,y):
    h=[z for z in nb(y) if z in H]; lab=y in F
    if len(h)!=2 or any((z in F)==lab for z in nb(y) if z not in H): return 0
    if any(z in H for x in h for z in nb(x)) or any((z in F)==lab for x in h for z in nb(x) if z!=y): return 0
    if h[0][0]==h[1][0] or h[0][1]==h[1][1]: return 1
    w=(h[0][0]+h[1][0]-y[0],h[0][1]+h[1][1]-y[1]); return 0 if w in H else 2
def mult(H,F,y):
    h=[z for z in nb(y) if z in H]; lab=y in F; m=len(h)
    if m==2 and all((z in F)!=lab for z in nb(y) if z not in H) and any((z in F)==lab for x in h for z in nb(x) if z not in H and z!=y): return 2.5
    return (0,1.03,2,3,4)[m]
def hop(H,F,i,y):
    x=H[i]; G=set(F); lab=y in F
    if lab: G.discard(y)
    else: G.add(x)
    K=list(H); K[i]=y; return tuple(K),frozenset(G)
def cost(H,F,P):
    J,V,lam,us,ut=P; tot=0; low=set(); st=set()
    for i,x in enumerate(H):
        for y in nb(x):
            if y in H: continue
            K,G=hop(H,F,i,y); s=star(H,F,y); t=star(K,G,x)
            if s:
                if y not in st: st.add(y); tot+=(us,ut)[s-1]
                continue
            if t: low.add(x); continue
            a0,v0=D0(H,F,J,V); a1,v1=D0(K,G,J,V); q=a1-a0; v=v1-v0; sg=(q>1e-9)-(q<-1e-9) or (v>1e-9)-(v<-1e-9)
            M=1 if sg==0 else (mult(K,G,x) if sg>0 else mult(H,F,y)); z=(q+v)/(2*M); tot+=math.sqrt(1+z*z)-z
    return tot+lam*len(low)
def run(seeds,depth,cap,P):
    idx={};order=[];cur=[]
    def put(H,F):
        S=tuple(sorted(H))
        if (S,F) not in idx: idx[(S,F)]=len(order);order.append((S,F));return True
        return False
    for H,F in seeds:
        if put(H,frozenset(F)): cur.append((tuple(sorted(H)),frozenset(F)))
    for _ in range(depth):
        nx=[]
        for H,F in cur:
            for i in range(len(H)):
                for y in nb(H[i]):
                    if y in H or len(order)>=cap: continue
                    K,G=hop(H,F,i,y)
                    if put(K,G): nx.append((tuple(sorted(K)),G))
        cur=nx
    R=[];C=[];W=[]
    for k,(H,F) in enumerate(order):
        for i in range(len(H)):
            for y in nb(H[i]):
                if y in H: continue
                K,G=hop(H,F,i,y);S=tuple(sorted(K));j=idx.get((S,G))
                if j is None: continue
                inv=sum(1 for a in range(len(K)) for b in range(a) if K[b]>K[a]); R.append(k);C.append(j);W.append(-1.0 if inv%2==0 else 1.0)
    n=len(order);T=sp.csr_matrix((W,(R,C)),shape=(n,n));assert abs(T-T.T).max()<1e-12
    K=sp.diags([cost(H,F,P) for H,F in order]); lo=lambda A: sla.eigsh(A,k=1,which="SA",tol=1e-7,ncv=60,maxiter=20000)[0][0] if n>70 else np.linalg.eigvalsh(A.toarray())[0]
    return n,lo(K+T),lo(K-abs(T))
if __name__=="__main__":
    pts=[tuple(map(float,l.split())) for l in open(sys.argv[1])];rnd=random.Random(3);bad=0
    pairs=[(((x,y),(x+a,y+b)),()) for x in range(5) for y in range(5) for a,b in ((1,0),(0,1))]
    sets=[("2 holes, pairs in a 5x5 box",pairs,3,6000)]
    for n in (2,3,4):
        for r in range(4):
            sd=[]
            for _ in range(12):
                H=[(0,0)]
                while len(H)<n:
                    p=rnd.choice(H);q=(p[0]+rnd.randint(-2,2),p[1]+rnd.randint(-2,2))
                    if q not in H: H.append(q)
                F=set()
                for _ in range(rnd.randint(0,4)):
                    p=rnd.choice(H);q=(p[0]+rnd.randint(-2,2),p[1]+rnd.randint(-2,2))
                    if q not in H: F.add(q)
                sd.append((tuple(H),tuple(F)))
            sets.append(("%d holes, random start %d"%(n,r),sd,4,4000))
    for name,sd,dep,cap in sets:
        for P in (pts[0],pts[1],pts[7]):
            n,e,f=run(sd,dep,cap,P);bad+=e<-1e-6
            print("%-28s J=%g V=%g configurations=%d lowest eigenvalue of cost-hopping: %.6f  without signs: %.4f"%(name,P[0],P[1],n,e,f),flush=True)
    print("OPERATOR TEST","FAILED" if bad else "PASSED")
