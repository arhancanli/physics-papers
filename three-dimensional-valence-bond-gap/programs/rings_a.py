#!/usr/bin/env python3
"""Program A for the ring Hamiltonian: checks that the steps in ring_order.txt build a region that contains the box of 3x3x3 cells,
computes the angle bound of every step, and the constant M_l with H_box <= M_l H_ring."""
import itertools, math, collections, os
from functools import lru_cache
BOND = [(0,1,(0,0,0)),(0,2,(0,0,0)),(0,3,(0,0,0)),(1,2,(1,0,0)),(2,3,(0,1,0)),(3,1,(0,0,1))]
@lru_cache(None)
def nbrs(v):
    i,z=v; r=[]
    for a,b,s in BOND:
        if a==i: r.append((b,tuple(x+y for x,y in zip(z,s))))
        if b==i: r.append((a,tuple(x-y for x,y in zip(z,s))))
    return tuple(r)
def comps(V):
    V=set(V); n=0; lab={}
    while V:
        s=[V.pop()]; lab[s[0]]=n
        while s:
            for w in nbrs(s.pop()):
                if w in V: V.remove(w); lab[w]=n; s.append(w)
        n+=1
    return lab
def angle(X,Y,l):
    """None if (H1),(H2) fail; else bound for c(X,Y)"""
    B=X&Y
    if not B or len(set(comps(B).values()))>1: return None
    A=X-B; C=Y-B
    if any(w in A for v in C for w in nbrs(v)): return None
    legs={v:[('A' if w in A else 'C' if w in C else '0',w) for w in nbrs(v) if w not in B] for v in B}; legs={v:x for v,x in legs.items() if x}
    if max(len(x) for x in legs.values())>2: return None
    h3=True
    for T in (A,C):
        near=[w for x in legs.values() for t,w in x if w in T]
        if len(set(near))<len(near) or any(q in near for p in near for q in nbrs(p)): h3=False
    kind={}
    for v,x in legs.items():
        if len(x)==2:
            s={t for t,_ in x}; kind[v]='M' if s=={'A','C'} else 'C' if 'C' in s else 'A'
    grp={(v,w):(t if t!='0' else (kind[v] if kind.get(v) in('A','C') else '')) for v,x in legs.items() for t,w in x}
    t=2**(-(l-1)/2); h=1/(1-t*t); kap=.5*math.sqrt((1+(1 if l%2 else 2)*t*t)*h) if h3 else 1.
    tot=collections.Counter()
    def com(path,ends):
        P=set(path); r=[]
        for G in 'CA':
            gv={v for (v,w),g in grp.items() if g==G}
            r.append(not any(grp[e]==G for e in ends) and not(gv&P) and len({c for v,c in comps(B-P).items() if v in gv})<=1)
        return tuple(r)
    def add(path,e,f):
        n=len(path)
        if n==1 and kind.get(path[0]) in('A','C'): return
        k=sum(kind.get(v) in('A','C') for v in path); a=t**(n+1)*2**(-(n-1)/2)*h**k
        if {e[0],f[0]}=={'A','C'} and kind.get(path[0]) not in('A','C') and kind.get(path[-1]) not in('A','C'): a*=max(kap,2**-.5) if l%2 and n%2==0 else kap
        tot[com(path,((path[0],e[1]),(path[-1],f[1])))]+=a
    def walk(p,S,l0):
        v=p[-1]
        for f in legs.get(v,()):
            if (len(p)==1 and l0<f) or (len(p)>1 and p[0]<v): add(p,l0,f)
        for w in nbrs(v):
            if w in B and w not in S: walk(p+[w],S|{w},l0)
    for v in legs:
        for e in legs[v]: walk([v],{v},e)
    loops=set()
    def cyc(p,S):
        for w in nbrs(p[-1]):
            if w==p[0] and len(p)>2: loops.add(frozenset(p))
            elif w in B and w>p[0] and w not in S: cyc(p+[w],S|{w})
    for v in B: cyc([v],{v})
    for q in loops: tot[com(q,())]+=2*(t/2**.5)**len(q)*h**sum(kind.get(v) in('A','C') for v in q)
    s=sum(tot.values()); e=math.exp(s)-1; mu=tot[(False,False)]+e-s
    if e>=1: return None
    c=(mu+(tot[(True,False)]+mu)*(tot[(False,True)]+mu)/(1-e))/(1-e); return c if c<1 else None
def read(name):
    out = []
    for line in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),name)):
        if line[0]!='#': out.append([[(int(v[0]),tuple(map(int,v[2:].split(',')))) for v in g.split()] for g in line.split('|')])
    return out
def cls(g): return tuple(min(v[1][k] for v in g)%2 for k in range(3))+tuple(len({v[1][k] for v in g}) for k in range(3))   # class modulo translations by two cells
if __name__=="__main__":
    steps = read('ring_order.txt'); box = {(i,c) for i in range(4) for c in itertools.product(range(3),repeat=3)}
    for Y in steps:
        for g in Y:                                # a cycle of ten vertices in four cells is a square ring
            assert len(set(g))==10 and all(g[(k+1)%10] in nbrs(g[k]) for k in range(10)) and len({v[1] for v in g})==4
            assert all(-1<=x<=3 for v in g for x in v[1])
    assert len(steps[0])==1; pieces = [frozenset().union(*map(frozenset,Y)) for Y in steps]; assert box<=frozenset().union(*pieces)
    print("steps:", len(steps), "| rings used:", sum(map(len,steps)), "| steps with two rings:", sum(len(Y)==2 for Y in steps), "| the region contains the box: True")
    for l in range(6,12):
        R = pieces[0]; cs = []
        for Y in pieces[1:]: cs.append(angle(R,Y,l)); R = R|Y
        f = 1.; co = collections.Counter(); inner = []
        for j in range(len(steps)-1,-1,-1):
            if j: f /= 1-cs[j-1]
            if len(steps[j])==1: co[cls(steps[j][0])] += f
            else:
                c = angle(frozenset(steps[j][0]),frozenset(steps[j][1]),l); inner.append(c)
                for g in steps[j]: co[cls(g)] += f/(1-c)
        print("RESULT l=%d largest angle bound %.4f, inside two-ring steps %.4f, product %.3f, M_l = %.4f, classes %d"%(l,max(cs),max(inner),f,max(co.values()),len(co)))
