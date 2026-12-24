#!/usr/bin/env python3
"""Program B for the ring Hamiltonian: same input ring_order.txt, angle bounds from angles_b.py (separate search, interval arithmetic)."""
import os, collections, itertools
from mpmath import iv
import sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from angles_b import Overlap, nb, box
here = os.path.dirname(os.path.abspath(__file__)); steps = []
for line in open(os.path.join(here,'ring_order.txt')):
    if line.startswith('#'): continue
    steps.append([tuple(tuple(int(x) for x in v.replace(':',',').split(',')) for v in part.split()) for part in line.split('|')])
sq = set()                                         # all square rings in the cells -1..3, as sets of vertices, from the unit squares of the cubic lattice
port = {(0,1):1,(0,-1):2,(1,1):2,(1,-1):3,(2,1):3,(2,-1):1}
for z in itertools.product(range(-1,4),repeat=3):
    for a,b in ((0,1),(0,2),(1,2)):
        if z[a]==3 or z[b]==3: continue
        s = set()
        for da,db in ((0,0),(1,0),(1,1),(0,1)):
            c = list(z); c[a] += da; c[b] += db; p,q = port[(a,1-2*da)],port[(b,1-2*db)]; s |= {(p,*c),(q,*c)}|({(0,*c)} if p!=q else set())
        assert len(s)==10 and all(sum(r in s for r in nb(p))==2 for p in s); sq.add(frozenset(s))
rings = [[frozenset(g) for g in Y] for Y in steps]; assert all(g in sq for Y in rings for g in Y) and len(rings[0])==1
region = rings[0][0]; ov = []; inn = {}
for k,Y in enumerate(rings):
    if len(Y)==2: inn[k] = Overlap(Y[0],Y[1])
    if k: U = frozenset().union(*Y); ov.append(Overlap(region,U)); region = region|U
assert box<=region
low = lambda g: tuple(min(p[k] for p in g)%2 for k in (1,2,3))+tuple(sorted(k for k in (1,2,3) if len({p[k] for p in g})==2))
print("steps", len(rings), "rings", sum(map(len,rings)), "| steps in which (H3) fails:", sum(not p.h3 for p in ov))
up = lambda x: float(x.b)+5e-5
for l in range(6,12):
    c = [p.bound(l) for p in ov]; w = iv.mpf(1); tot = collections.defaultdict(lambda: iv.mpf(0)); im = 0
    for k in range(len(rings)-1,-1,-1):
        if k: w = w/(1-c[k-1])
        v = w
        if len(rings[k])==2: x = inn[k].bound(l); im = max(im,up(x)); v = w/(1-x)
        for g in rings[k]: tot[low(g)] += v
    S = 2*sum(Overlap(box,frozenset((p[0],p[1]+2*o[0],p[2]+2*o[1],p[3]+2*o[2]) for p in box)).bound(l) for o in itertools.product((-1,0,1),repeat=3) if o>(0,0,0)) if l<10 else None
    M = max((x.b for x in tot.values()))
    print("RESULT l=%d largest angle bound %.4f, inside two-ring steps %.4f, product %.3f, M_l < %.4f"%(l,max(map(up,c)),im,float(w.b)+5e-4,float(M)+5e-5), "" if S is None else "(1-S_l)/M_l > %.5f"%(float(((1-S)/iv.mpf(M)).a)-5e-6))
