#!/usr/bin/env python3
"""Program B for the sum S_l of the 26 angle bounds. Written separately from angles_a.py: the net is the maximal abelian cover of K4,
only 13 of the 26 overlaps are listed (one of each pair +o, -o), strands are found by a recursive search from the smaller end,
and the bound is evaluated in interval arithmetic."""
import itertools, collections
from mpmath import iv
iv.dps = 30
V = {(0,1):(0,0,0),(0,2):(0,0,0),(0,3):(0,0,0),(1,2):(1,0,0),(2,3):(0,1,0),(3,1):(0,0,1)}
AD = {i:[] for i in range(4)}
for (i,j),v in V.items(): AD[i].append((j,v)); AD[j].append((i,tuple(-x for x in v)))
nb = lambda p: [(j,p[1]+v[0],p[2]+v[1],p[3]+v[2]) for j,v in AD[p[0]]]
box = frozenset((i,)+c for c in itertools.product(range(3),repeat=3) for i in range(4))
shift = lambda X,o: frozenset((p[0],p[1]+o[0],p[2]+o[1],p[3]+o[2]) for p in X)
def comps(S):
    S = set(S); out = []
    while S:
        q = [S.pop()]; c = set(q)
        while q:
            for r in nb(q.pop()):
                if r in S: S.discard(r); c.add(r); q.append(r)
        out.append(c)
    return out
class Overlap:
    def __init__(s, X, Y):
        B = X&Y; A = X-B; C = Y-B
        assert B and len(comps(B))==1 and not any(q in C for p in A for q in nb(p))
        typ = lambda q: 'A' if q in A else 'C' if q in C else '0'
        L = {p:[(q,typ(q)) for q in nb(p) if q not in B] for p in B}; NB = {p:[q for q in nb(p) if q in B] for p in B}
        assert max(map(len,L.values()))<=2
        s.h3 = True
        for T in 'AC':
            out = [q for p in B for q,x in L[p] if x==T]
            if len(set(out))<len(out) or any(r in set(out) for q in out for r in nb(q)): s.h3 = False       # then no strand is treated as clean
        kind = {}; s.kinds = collections.Counter(); s.size = len(B)
        for p,T in L.items():
            if len(T)==2:
                u = {x for _,x in T}; kind[p] = 'M' if u=={'A','C'} else 'C' if 'C' in u else 'A'; s.kinds[kind[p]] += 1
        G = {p:[x if x!='0' else (kind[p] if kind.get(p) in ('A','C') else '0') for _,x in L[p]] for p in B}   # group of each leg
        LEG = {T:{p for p in B if T in G[p]} for T in 'AC'}
        order = {p:i for i,p in enumerate(sorted(B))}
        def cls(path, ends, others):          # commutes with F (no C leg involved), with E (no A leg involved)
            r = []
            for bad in 'CA':
                if bad in ends or bad in others: r.append(False); continue
                r.append(sum(1 for c in comps(B-set(path)) if c&LEG[bad])<=1)
            return tuple(r)
        nk = lambda path: sum(kind.get(p) in ('A','C') for p in path)
        s.strands = collections.Counter(); s.loops = collections.Counter()
        def rec(path, vis):
            p = path[-1]; a = path[0]; n = len(path)
            if n>=2 and L[p] and order[p]>order[a]:
                for i in range(len(L[a])):
                    for j in range(len(L[p])):
                        ends = [G[a][i],G[p][j]]
                        clean = s.h3 and {L[a][i][1],L[p][j][1]}=={'A','C'} and kind.get(a) not in ('A','C') and kind.get(p) not in ('A','C')
                        oth = [G[a][k] for k in range(len(L[a])) if k!=i]+[G[p][k] for k in range(len(L[p])) if k!=j]+[g for x in path[1:-1] for g in G[x]]
                        s.strands[(n,nk(path),cls(path,ends,oth),clean)] += 1
            for q in NB[p]:
                if q not in vis: vis.add(q); path.append(q); rec(path,vis); path.pop(); vis.discard(q)
        for p in B:
            if L[p]: rec([p],{p})
        def rec2(s0, path, vis):
            p = path[-1]; n = len(path)
            for q in NB[p]:
                if q==s0 and n>=3: s.loops[(n,nk(path),cls(path,[],[g for x in path for g in G[x]]))] += 1
                elif q not in vis and order[q]>order[s0]: vis.add(q); path.append(q); rec2(s0,path,vis); path.pop(); vis.discard(q)
        for p in B: rec2(p,[p],{p})
        for k in s.loops: s.loops[k] //= 2    # both directions were found
        if s.kinds['M']: s.strands[(1,0,(False,False),s.h3)] += s.kinds['M']
    def bound(s, l):
        t2 = iv.mpf(1)/2**(l-1); t = iv.sqrt(t2); r2 = iv.sqrt(iv.mpf(2)); h = 1/(1-t2)
        kap = iv.sqrt((1+(t2 if l%2 else 2*t2))/(1-t2))/2; d = collections.defaultdict(lambda: iv.mpf(0))
        for (L,n,c,clean),m in s.strands.items():
            w = t**(L+1)/r2**(L-1)*h**n
            if clean: w *= 1/r2 if (l%2 and L%2==0) else kap
            d[c] += m*w
        for (L,n,c),m in s.loops.items(): d[c] += m*2*(t/r2)**L*h**n
        sig = sum(d.values()); e = iv.exp(sig)-1
        if e.b>=1: return None
        mu = d[(False,False)]+e-sig
        return (mu+(d[(True,False)]+mu)*(d[(False,True)]+mu)/(1-e))/(1-e)
if __name__=="__main__":
    ov = [(o,Overlap(box,shift(box,tuple(2*k for k in o)))) for o in itertools.product((-1,0,1),repeat=3) if o>(0,0,0)]
    assert all(p.h3 for _,p in ov)
    for o,p in ov: print(o, "vertices", p.size, "kinds", dict(sorted(p.kinds.items())), "strands", sum(p.strands.values()), "loops", sum(p.loops.values()))
    print("vertices of kind M in the 26 overlaps:", 2*sum(p.kinds['M'] for _,p in ov))
    up = lambda x: float(x.b)+5e-5
    for l in range(6,13):
        b = [p.bound(l) for _,p in ov]; S = 2*sum(b)
        groups = collections.defaultdict(float)
        for (o,p),x in zip(ov,b): groups[(p.size,p.kinds['M'])] = max(groups[(p.size,p.kinds['M'])],up(x))
        print("RESULT l=%d S_l < %.4f, 1-S_l > %.4f | largest bound by (vertices, kind M):"%(l,up(S),float((1-S).a)-5e-5), {k:"%.4f"%v for k,v in sorted(groups.items())})
