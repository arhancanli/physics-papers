# Program b, written separately from graphs_a.py: vertex sets as bit masks, cuts, and trees found by exhaustive search instead of union-find.
# usage: graphs_b.py test | control     (control: inequality (6.2) with the rate 1/2 instead of 1/6 must fail)
# 1. all pairings for n = 2, 3: the sum over cores and nested families of H^(|F|+1) against the recursions (7.1), (7.2) without insertions
# 2. random cores, n = 3..6: exponents, lines across the cut of the worst path edge, inequality (6.2)
import itertools, random, math, sys
from fractions import Fraction as Fr
def pairings(L):
    if not L: yield []; return
    a=L[0]
    for i in range(1,len(L)):
        for r in pairings(L[1:i]+L[i+1:]): yield [(a,L[i])]+r
def cutsize(W,E): return sum(1 for a,b in E if (W>>a&1)!=(W>>b&1))
def core(n,x,y,E):
    if x==y: return False
    full=(1<<n)-1
    for W in range(1,full):
        c=cutsize(W,E); ex=(W>>x&1)+(W>>y&1)
        if c<2: return False                       # disconnected or bridge
        if ex==0 and c==2: return False
    return True
def connected_sub(S,E):                             # S tuple of line numbers
    vs=set(E[S[0]]); ch=True; left=list(S)
    while ch:
        ch=False
        for k in list(left):
            if E[k][0] in vs or E[k][1] in vs: vs|=set(E[k]); left.remove(k); ch=True
    return None if left else vs
def families(n,E):                                  # numbers of nested families of 4-leg proper subgraphs by size
    subs=[]
    for m in range(1,(1<<len(E))-1):
        S=tuple(k for k in range(len(E)) if m>>k&1); vs=connected_sub(S,E)
        if vs and 4*len(vs)-2*len(S)==4: subs.append((m,sum(1<<v for v in vs)))
    cnt={}
    def rec(i,ch):
        cnt[len(ch)]=cnt.get(len(ch),0)+1
        for j in range(i,len(subs)):
            if all(((subs[j][0]&c[0]) in (subs[j][0],c[0])) if (subs[j][1]&c[1]) else True for c in ch): rec(j+1,ch+[subs[j]])
    rec(0,[]); return cnt
def majorant(N,J):                                  # coefficients of U and Q: U = x + H sum_{s>=2} (4s)^{2s}/s! U^s ; Q = J[16(U-x) + sum_{s>=2} ...]
    def mul(a,b): 
        r=[Fr(0)]*(N+1)
        for i,p in enumerate(a):
            if p:
                for j in range(N+1-i): r[i+j]+=p*b[j]
        return r
    U=[Fr(0)]*(N+1);U[1]=Fr(1)
    for _ in range(N):
        P=[Fr(1)]+[Fr(0)]*N; T=[Fr(0)]*(N+1)
        for s in range(1,N+1):
            P=mul(P,U)
            if s>=2:
                c=Fr((4*s)**(2*s),math.factorial(s)); T=[t+c*p for t,p in zip(T,P)]
        V=[J*t for t in T]; V[1]+=1; U=V
    Q=[J*(16*(u-(1 if i==1 else 0))+t) for i,(u,t) in enumerate(zip(U,T))]
    return U,Q
MODE=sys.argv[1]; RATE=Fr(1,6) if MODE=='test' else Fr(1,2)
for n in ((2,3) if MODE=='test' else ()):
    H=[v for v in range(n) for _ in range(4)]; idx=list(range(4*n)); agg={}; ng=0; cache={}
    for x,y in itertools.permutations(idx,2):
        if H[x]==H[y]: continue
        for p in pairings([i for i in idx if i not in (x,y)]):
            E=tuple(sorted(tuple(sorted((H[a],H[b]))) for a,b in p)); key=(H[x],H[y],E)
            if key not in cache: cache[key]=families(n,E) if core(n,H[x],H[y],E) else None
            c=cache[key]
            if c: 
                ng+=1
                for k,v in c.items(): agg[k]=agg.get(k,0)+v
    for J in (1,3,10):
        lhs=Fr(sum(v*J**(k+1) for k,v in agg.items()),math.factorial(n)); U,Q=majorant(n,J)
        # the majorant counts partial pairings with the two external half edges unpaired: (4s)^{2s} includes their choice
        print(f"n={n} H={J} labelled core pairings {ng}: sum/n! = {float(lhs):.4g}  majorant {float(Q[n]):.4g}  ok={lhs<=Q[n]}",flush=True); assert lhs<=Q[n]
rng=random.Random(11); done=0
while done<4000:
    n=rng.choice([3,4,5,6]); h=[v for v in range(n) for _ in range(4)]; rng.shuffle(h); x,y=h[0],h[1]; E=[(h[i],h[i+1]) for i in range(2,4*n,2)]
    if not core(n,x,y,E): continue
    mu=[rng.randint(0,rng.choice([1,3,8])) for _ in E]; I=max(mu); done+=1
    trees=[]
    if n<=5:
        best=None
        for S in itertools.combinations(range(len(E)),n-1):
            if any(E[k][0]==E[k][1] for k in S): continue
            vs=connected_sub(S,E)
            if vs and len(vs)==n:
                w=sum(mu[k] for k in S)
                if best is None or w<best: best=w; trees=[S]
                elif w==best: trees.append(S)
    else:
        S=[];vs=[1<<v for v in range(n)]
        for k in sorted(range(len(E)),key=lambda k:(mu[k],rng.random())):
            a=[m for m in vs if m>>E[k][0]&1][0]; b=[m for m in vs if m>>E[k][1]&1][0]
            if a!=b: vs.remove(a);vs.remove(b);vs.append(a|b);S.append(k)
        trees=[tuple(S)]
    dec=Fr(0); comp_at=[]
    for i in range(I):
        rest=set(k for k in range(len(E)) if mu[k]<=i); cl=[]
        while rest:
            k=rest.pop(); vs=set(E[k]); ls={k}; grow=True
            while grow:
                add={q for q in rest if E[q][0] in vs or E[q][1] in vs}; grow=bool(add)
                for q in add: vs|=set(E[q])
                ls|=add; rest-=add
            Ex=4*len(vs)-2*len(ls); assert Ex>=4; dec+=Fr(Ex,2)-2; cl.append((frozenset(vs),frozenset(ls),Ex))
        comp_at.append(cl)
    for S in trees[:6]:
        assert sum(mu)-2*sum(mu[k] for k in range(len(E)) if k not in S)==-I-dec
        # side of x after removal of each tree edge
        worst=None
        for k in S:
            side={x}; ch=True
            while ch:
                ch=False
                for q in S:
                    if q!=k and (E[q][0] in side)!=(E[q][1] in side): side|=set(E[q]); ch=True
            if y not in side and (worst is None or mu[k]>mu[worst[0]]): worst=(k,side)
        k,side=worst; cr=[q for q in range(len(E)) if q!=k and (E[q][0] in side)!=(E[q][1] in side)]
        assert len(cr)>=2 and len(cr)%2==0 and all(mu[q]>=mu[k] and q not in S for q in cr)
    # inequality (6.2): product over half-edges
    F=set(ls for cl in comp_at for vs,ls,Ex in cl if Ex==4); nodes=list(F)+[frozenset(range(len(E)))]; expo=Fr(0)
    for f in nodes:
        kids=[g for g in F if g<f and not any(g<g2<f for g2 in F)]; Lf=f-frozenset().union(*kids) if kids else f
        fv=set(v for k in f for v in E[k]); blocks=[set(v for k in g for v in E[k]) for g in kids]; used=set().union(*blocks) if blocks else set()
        blocks+=[{v} for v in fv-used]; assert Lf
        for B in blocks:
            hs=[mu[k] for k in Lf for v in E[k] if v in B]
            assert hs and len(hs)<=4
            expo+=sum((t-min(hs))*RATE for t in hs)
    if dec<expo:
        assert MODE=='control',(E,mu)
        print('fails for the core',E,'indices',mu,': decay',float(dec),'<',float(expo)); print('RESULT VIOLATION: inequality (6.2) is false with the rate 1/2'); sys.exit(0)
print("RESULT OK:",done,"random cores, all statements hold")
