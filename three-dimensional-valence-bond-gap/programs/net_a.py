#!/usr/bin/env python3
"""Facts about the net (10,3)-a used in the paper, program A.
The net is given by cells: vertices (i,z), i=0,1,2,3, z in Z^3; bonds (0,z)-(j,z), (1,z)-(2,z+e1), (2,z)-(3,z+e2), (3,z)-(1,z+e3)."""
import itertools, collections
from mpmath import iv
BOND = [(0,1,(0,0,0)),(0,2,(0,0,0)),(0,3,(0,0,0)),(1,2,(1,0,0)),(2,3,(0,1,0)),(3,1,(0,0,1))]
def nbrs(v, N=None):
    i,z = v; r = []
    for a,b,s in BOND:
        if a==i: r.append((b,tuple(x+y for x,y in zip(z,s))))
        if b==i: r.append((a,tuple(x-y for x,y in zip(z,s))))
    return [(j,tuple(c%N for c in w)) for j,w in r] if N else r
def cycles(u, v, Lmax, keep=()):
    """simple cycles through the chain u-v, by length; a walk is cut when it can no longer return in time"""
    d = {u:0}; front = [u]
    for r in range(1, Lmax//2+2):
        new = []
        for p in front:
            for q in nbrs(p):
                if q not in d: d[q] = r; new.append(q)
        front = new
    cnt = collections.Counter(); kept = []
    def go(path, seen):
        n = len(path)
        for q in nbrs(path[-1]):
            if q==u and n>2:
                cnt[n] += 1
                if n in keep: kept.append(tuple(path))
            elif q not in seen and d.get(q,Lmax)<=Lmax-n: go(path+[q], seen|{q})
    go([u,v], {u,v}); return cnt, kept
CH = [((a,(0,0,0)),(b,s)) for a,b,s in BOND]
edges = lambda g: {frozenset((g[k],g[(k+1)%len(g)])) for k in range(len(g))}
def main():
    C = [cycles(u,v,21,(10,)) for u,v in CH]
    print("simple cycles through a chain, length:number", dict(sorted(C[0][0].items())), "| same for the six chains of a cell:", all(c[0]==C[0][0] for c in C))
    squares = [[g for g in c[1] if len({p[1] for p in g})==4] for c in C]
    print("ten-rings through a chain:", {len(c[1]) for c in C}, "| square rings through a chain, by chain:", [len(s) for s in squares])
    print("K = number of chains on a common square ring with a given chain, itself included:", max(len(set().union(*(edges(g) for g in s))) for s in squares))
    print("the square rings through a chain have only this chain in common:", all(set.intersection(*(edges(g) for g in s))=={frozenset(c)} for s,c in zip(squares,CH)))
    sq = {}
    for s in squares:
        for g in s:
            m = [min(p[1][k] for p in g) for k in range(3)]; h = tuple((p[0],tuple(p[1][k]-m[k] for k in range(3))) for p in g); sq[frozenset(h)] = h
    sq = list(sq.values()); print("square rings per cell:", len(sq), "| chords:", [sum(q in g for p in g for q in nbrs(p))//2-10 for g in sq])
    X = {(i,c) for i in range(4) for c in itertools.product(range(3),repeat=3)}
    print("box of 3x3x3 cells: vertices", len(X), "chains", len({frozenset((p,q)) for p in X for q in nbrs(p)}), "| chains of a square ring", {len({frozenset((p,q)) for p in g for q in nbrs(p)}) for g in sq})
    for N in (3,4,5,6):
        E = {}
        for i in range(4):
            for c in itertools.product(range(N),repeat=3):
                for q in nbrs((i,c),N): E.setdefault(frozenset(((i,c),q)),len(E))
        piv = {}; n = 0
        for g in sq:
            for c in itertools.product(range(N),repeat=3):
                h = [(p[0],tuple((x+y)%N for x,y in zip(p[1],c))) for p in g]; n += 1
                m = 0
                for e in edges(h): m ^= 1<<E[e]
                while m:
                    b = m.bit_length()
                    if b in piv: m ^= piv[b]
                    else: piv[b] = m; break
        print("torus N=%d: vertices %d, chains %d, square rings %d, dim cycles - rank of the square rings = %d"%(N,4*N**3,len(E),n,len(E)-4*N**3+1-len(piv)))
    for N in (6,8,10):
        box = lambda o: {(i,tuple((a+b)%N for a,b in zip(o,c))) for i in range(4) for c in itertools.product(range(3),repeat=3)}
        ch = lambda S: {frozenset((p,q)) for p in S for q in nbrs(p,N)}
        X = box((0,0,0)); EX = ch(X); st = collections.Counter()
        for o in itertools.product(range(0,N,2),repeat=3):
            if o==(0,0,0): continue
            Y = box(o); B = X&Y; A = X-Y; D = Y-X
            if not B: st[("no common vertex, common chains",len(EX&ch(Y)))] += 1; continue
            todo = [next(iter(B))]; seen = set(todo)
            while todo:
                for q in nbrs(todo.pop(),N):
                    if q in B and q not in seen: seen.add(q); todo.append(q)
            ok = seen==B and not any(q in D for p in A for q in nbrs(p,N)) and all(sum(q not in B for q in nbrs(p,N))<=2 for p in B)
            for T in (A,D):
                near = {p for p in T if any(q in B for q in nbrs(p,N))}
                ok = ok and all(sum(q in B for q in nbrs(p,N))==1 for p in near) and not any(q in near for p in near for q in nbrs(p,N))
            st[("common vertices",len(B),"hypotheses (H1)-(H3)",ok)] += 1
        print("torus N=%d:"%N, dict(st))
    # the inequality Psi(b) < b, l = 3, reserve 0.01 per chain, in interval arithmetic
    iv.dps = 30; b = iv.mpf('0.001'); K = 37
    g = iv.sqrt(iv.mpf(3)/8)/2*iv.exp(iv.mpf('0.01'))*iv.exp(K*b)*(1+b)**K
    psi = sum(4*m*g**L for L,m in C[0][0].items())+(2*g)**22/(1-(2*g)**2)
    print("b = 0.001, reserve 0.01, l = 3: 2g < %.4f, Psi(b)/b < %.4f, Psi(b) < b: %s"%(float((2*g).b)+5e-5,float((psi/b).b)+5e-5,bool(psi.b<b.a)))
    print("RESULT net_a done")
main()
