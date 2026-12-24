#!/usr/bin/env python3
"""Sum of the 26 angle bounds (the two lemmas of the section on angles), all simple strands, no cut-off.
The column "simple lemma" is an older, weaker bound that the paper does not use.
Net: vertices (i,z), z in Z^3; bonds (0,z)-(j,z), (1,z)-(2,z+e1), (2,z)-(3,z+e2), (3,z)-(1,z+e3)."""
import itertools, math, sys, collections
BOND=[(0,1,(0,0,0)),(0,2,(0,0,0)),(0,3,(0,0,0)),(1,2,(1,0,0)),(2,3,(0,1,0)),(3,1,(0,0,1))]
add=lambda a,b:tuple(x+y for x,y in zip(a,b)); neg=lambda a:tuple(-x for x in a)
def nbrs(v):
    i,z=v; r=[]
    for a,b,s in BOND:
        if a==i: r.append((b,add(z,s)))
        if b==i: r.append((a,add(z,neg(s))))
    return r
def box(c): return {(i,add(c,d)) for i in range(4) for d in itertools.product(range(3),repeat=3)}
def comps(V):
    V=set(V); n=0; lab={}
    while V:
        s=[V.pop()]; lab[s[0]]=n
        while s:
            u=s.pop()
            for w in nbrs(u):
                if w in V: V.remove(w); lab[w]=n; s.append(w)
        n+=1
    return lab
def data(o, zerozero='A'):
    X=box((0,0,0)); Y=box(tuple(2*k for k in o)); B=X&Y
    assert B and len(set(comps(B).values()))==1
    legs=collections.defaultdict(list)          # vertex -> [(type,outer)]
    for v in B:
        for w in nbrs(v):
            if w not in B: legs[v].append(('A' if w in X else 'C' if w in Y else '0', w))
    for v in X-Y:
        assert not any(w in Y-X for w in nbrs(v))
    # hypotheses of the sharper lemma
    outer=collections.Counter(w for v in legs for t,w in legs[v] if t!='0'); assert max(outer.values())==1
    for T in 'AC':
        P=[w for v in legs for t,w in legs[v] if t==T]
        assert not any(w in P for p in P for w in nbrs(p))
    assert max(len(x) for x in legs.values())<=2
    kind={}
    for v,x in legs.items():
        if len(x)==2:
            s=''.join(sorted(t for t,_ in x))
            kind[v]={'AA':'A','0A':'A','00':zerozero,'CC':'C','0C':'C','AC':'M'}[s]
    grp={}                                       # leg -> group on which E (A) or F (C) acts
    for v,x in legs.items():
        for t,w in x:
            g=t if t!='0' else {'A':'A','C':'C'}.get(kind.get(v),'')
            grp[(v,w)]=g
    # strands: self-avoiding walks v1..vL in B with a leg at each end; loops: closed walks
    strands=[]; loops=set()
    def walk(p,S,l0):
        v=p[-1]
        for t,w in legs.get(v,()):
            if len(p)==1:
                if (l0[1],l0[0])<(w,t): strands.append((tuple(p),(v,l0[1],l0[0]),(v,w,t)))
            elif p[0]<v: strands.append((tuple(p),(p[0],l0[1],l0[0]),(v,w,t)))
        for w in nbrs(v):
            if w in B and w not in S: walk(p+[w],S|{w},l0)
    for v in legs:
        for l0 in legs[v]: walk([v],{v},l0)
    def cyc(p,S):
        for w in nbrs(p[-1]):
            if w==p[0] and len(p)>2: loops.add(frozenset(p))
            elif w in B and w>p[0] and w not in S: cyc(p+[w],S|{w})
    for v in B: cyc([v],{v})
    def commutes(path,ends,G):                   # with the projection acting on group G
        P=set(path)
        if any(grp[(e[0],e[1])]==G for e in ends): return False
        gv=[v for (v,w),g in grp.items() if g==G]
        if any(v in P for v in gv): return False
        lab=comps(B-P)
        return len({lab[v] for v in gv})<=1
    T=collections.Counter()
    for p,e,f in strands:
        L=len(p)
        if L==1 and kind.get(p[0]) in('A','C'): continue      # absorbed in the metric g
        n=sum(kind.get(v) in('A','C') for v in p)
        clean={e[2],f[2]}=={'A','C'} and kind.get(e[0]) not in('A','C') and kind.get(f[0]) not in('A','C')
        T[('s',L,n,clean,commutes(p,(e,f),'C'),commutes(p,(e,f),'A'))]+=1
    for lo in loops:
        n=sum(kind.get(v) in('A','C') for v in lo)
        T[('o',len(lo),n,False,commutes(lo,(),'C'),commutes(lo,(),'A'))]+=1
    old=collections.Counter()
    for p,e,f in strands: old[('s',len(p))]+=1
    for lo in loops: old[('o',len(lo))]+=1
    return T,collections.Counter(kind.values()),old,len(B)
def new_angle(T,t,odd,uniform=False):
    rho2=2*t*t if (not odd or uniform) else t*t
    kap=.5*math.sqrt((1+rho2)/(1-t*t))
    al=ga=mu=si=0.
    for (k,L,n,cl,cF,cE),m in T.items():
        a=2*(t/math.sqrt(2))**L if k=='o' else t**(L+1)*2**(-(L-1)/2)
        if cl: a*= max(kap,1/math.sqrt(2)) if ((odd or uniform) and L%2==0) else kap
        a*=m*(1-t*t)**(-n); si+=a
        if cF and not cE: al+=a
        elif cE and not cF: ga+=a
        elif not cE: mu+=a
    mu+=math.exp(si)-1-si; ep=math.exp(si)-1
    if ep>=1: return float('inf')
    return (mu+(al+mu)*(ga+mu)/(1-ep))/(1-ep)
def old_angle(k,old,t):
    s=sum(m*(2*(t/math.sqrt(2))**L if q=='o' else t**(L+1)*2**(-(L-1)/2)) for (q,L),m in old.items() if (q,L)!=('s',1))
    A,C,M=k['A'],k['C'],k['M']; ea=math.exp(A*t*t)-1; ec=math.exp(C*t*t)-1; e=math.exp((A+C+M)*t*t+s)-1
    if e>=1: return float('inf')
    x=e-ea-ec; return (x+(min(ea,ec)+x)*e)/(1-e)
if __name__=='__main__':
    D={}
    for o in itertools.product((-1,0,1),repeat=3):
        if any(o): D[o]=[data(o,z) for z in 'AC']
    print('overlaps',len(D),'sizes',dict(collections.Counter(d[0][3] for d in D.values())),'kind M in total',sum(d[0][1]['M'] for d in D.values()))
    if '-v' in sys.argv:
        for o,d in D.items(): print(o,d[0][3],dict(d[0][1]),sorted(d[0][2].items())[:9])
        for o,d in D.items(): print(o,sorted(d[0][0].items()))
    for l in range(4,11):
        t=2**(-(l-1)/2)
        So=sum(min(old_angle(d[1],d[2],t) for d in x) for x in D.values())
        a=[sum(new_angle(d[0],t,l%2==1) for x in D.values() for d in x[q:q+1]) for q in (0,1)]
        b=sum(min(new_angle(d[0],t,l%2==1) for d in x) for x in D.values())
        u=sum(min(new_angle(d[0],t,l%2==1,True) for d in x) for x in D.values())
        print('RESULT l=%d simple lemma %.4f | sharper lemma: {0,0} to A %.4f, to C %.4f, better of the two %.4f | same weights for all l %.4f'%(l,So,*a,b,u))
