# Test (not part of the proof): K - T >= 0 as a matrix on finite sets of configurations with exact fermionic signs; K = cost of the rules of the paper, written a third time
# (labels as sets, energies counted from scratch, Phi read from the certificate). Controls: without the signs, and with hops 4 per cent larger, a negative eigenvalue must appear for two holes.
# usage: test_operator.py DIR corner...
import math,random,sys,numpy as np,scipy.sparse as sp,scipy.sparse.linalg as sla
D4=((1,0),(-1,0),(0,1),(0,-1));DG=((1,1),(1,-1),(-1,1),(-1,-1));add=lambda p,e:(p[0]+e[0],p[1]+e[1]);nb=lambda p:[add(p,e) for e in D4]
RS=1/math.sqrt(5);vs=lambda p,q:max(1/math.hypot(p[0]-q[0],p[1]-q[1])-RS,0);l1=lambda p,q:abs(p[0]-q[0])+abs(p[1]-q[1]);R=5
class Corner:
    def __init__(s,D,n):
        s.J,s.V,s.t,s.tp,s.ut,s.us,s.e=map(float,open("%s/%s.par"%(D,n)).read().split());s.f={(int(a),int(b)):float(c) for a,b,c in (l.split() for l in open("%s/%s.ph2"%(D,n)))};s.P={3:{},4:{}}
        for l in open("%s/%s.ph34"%(D,n)):
            a,k,v=l.split();a=int(a);k=int(k);h=[]
            for _ in range(a-1): h.append((k>>7&127,(k&127)-64));k>>=14
            s.P[a][s.can([(0,0)]+h)]=float(v)
    @staticmethod
    def can(h):
        im=[]
        for g in range(8):
            t=sorted(((lambda a,b:(b,a) if g&4 else (a,b))(-x if g&1 else x,-y if g&2 else y)) for x,y in h);o=t[0];im.append(tuple((a-o[0],b-o[1]) for a,b in t))
        return min(im)
    def Phi(s,h):
        left=list(h);v=1.
        while left:
            c=[left.pop()];ch=True
            while ch:
                ch=False
                for q in left[:]:
                    if any(l1(q,p)<=R+2 for p in c): c.append(q);left.remove(q);ch=True
            if len(c)==2:
                a,b=sorted((abs(c[0][0]-c[1][0]),abs(c[0][1]-c[1][1])),reverse=True);v*=s.f.get((a,b),1.)
            elif len(c)>2: v*=s.P[len(c)][s.can(c)]
        return v
def D0(H,F,J,V):
    a=sum(1 for i,p in enumerate(H) for q in H[:i] if l1(p,q)==1);b=sum(1 for f in F for z in nb(f) if z not in F and z not in H);return J/2*(b-a),V*sum(vs(p,q) for i,p in enumerate(H) for q in H[:i])
def star(H,F,y):
    h=[z for z in nb(y) if z in H];lab=y in F
    if len(h)!=2 or any((z in F)==lab for z in nb(y) if z not in H): return 0
    if any(z in H for x in h for z in nb(x)) or any((z in F)==lab for x in h for z in nb(x) if z!=y): return 0
    if h[0][0]==h[1][0] or h[0][1]==h[1][1]: return 1
    w=(h[0][0]+h[1][0]-y[0],h[0][1]+h[1][1]-y[1]);return 0 if w in H else 2
def mult(H,F,y):
    h=[z for z in nb(y) if z in H];lab=y in F;m=len(h)
    if m==2 and all((z in F)!=lab for z in nb(y) if z not in H) and any((z in F)==lab for x in h for z in nb(x) if z not in H and z!=y): return 2.5
    return (0,1.03,2,3,4)[m]
def hop(H,F,i,y,diag):
    x=H[i];G=set(F);lab=y in F;G.discard(y)
    if lab==diag: G.add(x)
    K=list(H);K[i]=y;return tuple(K),frozenset(G)
def cost(H,F,c,memo):
    tot=0;st=set()
    for i,x in enumerate(H):
        for y in nb(x):
            if y in H: continue
            K,G=hop(H,F,i,y,False);s=star(H,F,y);t=star(K,G,x)
            if s:
                if y not in st: st.add(y);tot+=(c.us,c.ut)[s-1]
                continue
            if t==2: tot+=2*c.t**2/c.ut;continue
            if t==1:
                tot+=0 if all(l1(p,x)<=1 or l1(p,x)>R+3 for p in H) else 2*c.t**2/c.us;continue
            a0,v0=D0(H,F,c.J,c.V);a1,v1=D0(K,G,c.J,c.V);q=a1-a0;v=v1-v0;sg=(q>1e-9)-(q<-1e-9) or (v>1e-9)-(v<-1e-9)
            M=1 if sg==0 else (mult(K,G,x) if sg>0 else mult(H,F,y));z=(q+v)/(2*M);tot+=math.sqrt(c.t**2+z*z)-z
    if H not in memo: memo[H]=c.tp*sum(c.Phi(H[:i]+(add(x,e),)+H[i+1:]) for i,x in enumerate(H) for e in DG if add(x,e) not in H)/c.Phi(H)
    return tot+memo[H]
def norm(H,F,mom):
    S=sorted(H);o=S[0];return (tuple((x-o[0],y-o[1]) for x,y in S),frozenset((x-o[0],y-o[1]) for x,y in F)),(-1 if mom and (o[0]+o[1])&1 else 1)
def run(seeds,depth,cap,c,mom,mF,mr):
    # configurations up to translation, total momentum K0 (mom = 1: sign (-1)^{s_x+s_y} for a translation by s together with a flip of all labels) or 0
    idx={};order=[];cur=[]
    def put(H,F):
        k,_=norm(H,F,mom)
        if k not in idx: idx[k]=len(order);order.append(k);return k
    for H,F in seeds:
        k=put(H,frozenset(F));cur+=[k] if k else []
    for _ in range(depth):
        nx=[]
        for H,F in cur:
            for i in range(len(H)):
                for e in DG+D4:
                    y=add(H[i],e)
                    if y in H or len(order)>=cap: continue
                    KK=hop(H,F,i,y,e in DG)
                    if len(KK[1])>mF or max(l1(p,q) for p in KK[0] for q in KK[0])>mr: continue
                    k=put(*KK);nx+=[k] if k else []
        cur=nx
    Rr=[];C=[];W=[];W2=[]
    for k,(H,F) in enumerate(order):
        for i in range(len(H)):
            for e in D4+DG:
                y=add(H[i],e)
                if y in H: continue
                K,G=hop(H,F,i,y,e in DG);z,ts=norm(K,G,mom);j=idx.get(z)
                if j is None: continue
                sg=ts*(-1)**sum(1 for a in range(len(K)) for b in range(a) if K[b]>K[a]);g=e in DG;Rr.append(k);C.append(j);W.append(sg*(c.tp if g else -c.t));W2.append(sg*(-c.tp if g else -c.t))
    n=len(order);mk=lambda w:sp.csr_matrix((w,(Rr,C)),shape=(n,n));T=mk(W);assert abs(T-T.T).max()<1e-12;memo={}
    K=sp.diags([cost(H,F,c,memo) for H,F in order]);lo=lambda A:sla.eigsh(A,k=1,which="SA",tol=1e-6,ncv=60,maxiter=20000)[0][0] if n>70 else np.linalg.eigvalsh(A.toarray())[0]
    ab=sp.csr_matrix((-np.abs(W),(Rr,C)),shape=(n,n));return n,lo(K+T),lo(K+ab),lo(K+1.04*T)
if __name__=="__main__":
    rnd=random.Random(5);bad=0;ctl=[0,0];cs=[(n,Corner(sys.argv[1],n)) for n in sys.argv[2:]]
    sets=[("2 holes",[(((0,0),(1,0)),())],20,9000,3,9)]
    for n in (3,4):
        base=[((0,0),(0,1),(0,2),(1,1))[:n],((0,0),(0,1),(3,1),(3,2))[:n]];sd=[(H,()) for H in base]
        for _ in range(6):
            H=[(0,0)]
            while len(H)<n:
                p=rnd.choice(H);q=(p[0]+rnd.randint(-2,2),p[1]+rnd.randint(-2,2))
                if q not in H: H.append(q)
            sd.append((tuple(H),()))
        sets.append(("%d holes"%n,sd,20,9000,1,6 if n==3 else 5))
    for name,sd,dep,cap,mF,mr in sets:
        for nm,c in cs:
            for mom in (1,0):
                n,e,f,g=run(sd,dep,cap,c,mom,mF,mr);bad+=e<-1e-5;ctl[0]+=f<-1e-3;ctl[1]+=g<-1e-3
                print("%-8s %s momentum %s configurations=%d lowest eigenvalue of cost-hopping: %.6f  controls: all hops attractive %.4f, hops 4 per cent larger: %.4f"%(name,nm,("0","K0")[mom],n,e,f,g),flush=True)
    print("OPERATOR TEST","FAILED" if bad else "PASSED","controls with a negative eigenvalue:",ctl)
