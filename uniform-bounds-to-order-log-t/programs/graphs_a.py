# Program a: finite checks of Lemmas 3.1, 5.1 and 6.1 and of formula (5.1) on random and on all small graphs; union-find.
# usage: graphs_a.py test | control
import sys, random, itertools
def comps(n,edges):
    p=list(range(n))
    def f(x):
        while p[x]!=x: p[x]=p[p[x]]; x=p[x]
        return x
    for a,b in edges: p[f(a)]=f(b)
    return [f(x) for x in range(n)]
def random_graph(n,rng):
    h=[v for v in range(n) for _ in range(4)]; rng.shuffle(h); return (h[0],h[1]),[tuple(sorted((h[2*i],h[2*i+1]))) for i in range(1,2*n)]
def irreducible(n,ext,E):
    if ext[0]==ext[1] or len(set(comps(n,E)))>1: return False
    return all(len(set(comps(n,E[:i]+E[i+1:])))==1 for i in range(len(E)))
def insertion(n,ext,E):
    return any(sum(((m>>a)^(m>>b))&1 for a,b in E)==2 for m in range(1,1<<n) if not (m>>ext[0]&1 or m>>ext[1]&1))
def analyse(n,ext,E,mu,check=True):
    I=max(mu); dec=0; fam=set(); low=9
    for i in range(I):
        sub=[k for k in range(len(E)) if mu[k]<=i]
        if not sub: continue
        c=comps(n,[E[k] for k in sub])
        for r in set(c[E[k][0]] for k in sub):
            V=[v for v in range(n) if c[v]==r]; Lc=[k for k in sub if c[E[k][0]]==r]; Ex=4*len(V)-2*len(Lc)
            low=min(low,Ex); dec+=Ex/2-2
            if Ex==4: fam.add(frozenset(Lc))
    if check:
        tree=[]; p=list(range(n))
        def f(x):
            while p[x]!=x: x=p[x]
            return x
        for k in sorted(range(len(E)),key=lambda k:mu[k]):
            a,b=E[k]
            if f(a)!=f(b): p[f(a)]=f(b); tree.append(k)
        ch=[k for k in range(len(E)) if k not in tree]
        assert abs(sum(mu)-2*sum(mu[k] for k in ch)+I+dec)<1e-9,"exponents"
        cut1=lambda k: comps(n,[E[j] for j in tree if j!=k])
        path=[k for k in tree if cut1(k)[ext[0]]!=cut1(k)[ext[1]]]; ist=max(mu[k] for k in path); k=[q for q in path if mu[q]==ist][0]
        c=cut1(k); cut=[q for q in range(len(E)) if c[E[q][0]]!=c[E[q][1]]]
        assert len(cut)%2==1 and len(cut)>=3,"cut"; assert all(q in ch and mu[q]>=ist for q in cut if q!=k),"crossing lines"
    return dec,fam,low
def largest_family(E):
    subs=[]
    for m in range(1,(1<<len(E))-1):
        S=[k for k in range(len(E)) if m>>k&1]; vs=set(v for k in S for v in E[k]); c=comps(max(vs)+1,[E[k] for k in S])
        if len(set(c[v] for v in vs))==1 and 4*len(vs)-2*len(S)==4: subs.append((m,sum(1<<v for v in vs)))
    subs.sort(key=lambda x:bin(x[0]).count("1")); best=[0]
    def rec(i,ch):
        best[0]=max(best[0],len(ch))
        for j in range(i,len(subs)):
            m,v=subs[j]
            if all((m&a==a) or (v&b==0) for a,b in ch): rec(j+1,ch+[subs[j]])
    rec(0,[]); return best[0]
rng=random.Random(7)
if sys.argv[1]=="test":
    tested=0
    for n in range(2,8):
        good=0
        for _ in range(6000):
            ext,E=random_graph(n,rng)
            if not irreducible(n,ext,E) or insertion(n,ext,E): continue
            good+=1
            for _ in range(12):
                R=rng.choice([1,2,4,9,20]); r=analyse(n,ext,E,[rng.randint(0,R) for _ in E]); assert r[2]>=4,"E<4"; tested+=1
        print("n =",n,": random cores",good)
    seen=set()
    for n,Js in ((2,(4,8,16,32)),(3,(3,5,8,11))):
        for _ in range(300):
            ext,E=random_graph(n,rng)
            if not irreducible(n,ext,E) or insertion(n,ext,E): continue
            key=min(tuple(sorted(tuple(sorted((q[a],q[b]))) for a,b in E)) for q in itertools.permutations(range(n)))
            if key in seen: continue
            seen.add(key); f=largest_family(E); out=[]
            for J in Js: out.append(sum(2.**(-analyse(n,ext,E,mu,False)[0]) for mu in itertools.product(range(J),repeat=len(E)))/J**(f+1))
            assert out[-1]/out[-2]<1.25,"growth"
            print("n =",n,"core",E,": largest family",f,", scale sum / J^(f+1) for J =",Js,":",[round(x,2) for x in out])
    print("RESULT OK:",tested,"scale assignments of random cores, all statements hold")
else:   # insertion sets allowed: components with two external half-edges must appear and the product (5.2) grows with the number of scales
    bad=0; worst=0
    for _ in range(3000):
        ext,E=random_graph(5,rng)
        if not irreducible(5,ext,E) or not insertion(5,ext,E): continue
        for _ in range(6):
            dec,_,low=analyse(5,ext,E,[rng.randint(0,20) for _ in E],False)
            bad+=low<4; worst=min(worst,dec)
    print("graphs with insertion sets: components with E = 2 found",bad,"times; largest power",-worst)
    print("RESULT VIOLATION: without the removal of insertions the bound (5.2) grows like a power of 1/T" if bad and worst<-5 else "RESULT NONE")
