#!/usr/bin/env python3
"""Facts about the net (10,3)-a used in the paper, program B. The net is built from coordinates: points 8a of space group I4_132 in units
of one eighth of the cubic cell, neighbours at squared distance 8. Nothing is taken from net_a.py."""
import itertools
from decimal import Decimal as D, getcontext, ROUND_CEILING
from fractions import Fraction as Fr
base = [(1,1,1),(3,7,5),(7,5,3),(5,3,7)]; R = 6; pts = set()
for b in base:
    for n in itertools.product(range(-R,R+1),repeat=3):
        for c in ((0,0,0),(4,4,4)): pts.add(tuple(b[k]+8*n[k]+c[k] for k in range(3)))
diff = [d for d in itertools.product(range(-3,4),repeat=3) if sum(x*x for x in d)==8]
memo = {}
def N(p):
    if p not in memo:
        memo[p] = [q for q in (tuple(p[k]+d[k] for k in range(3)) for d in diff) if q in pts]; assert len(memo[p])==3
    return memo[p]
c0 = (1,1,1); star = [c0]+N(c0)
def lat(v): return all(x%4==0 for x in v) and len({(x//4)%2 for x in v})==1       # vector of the body-centred lattice
def cellkey(p):
    for s in star:
        v = tuple(p[k]-s[k] for k in range(3))
        if lat(v): return v
trans = sorted({cellkey(q) for p in star[1:] for q in N(p) if q!=c0}); pos = []
for v in trans:
    if tuple(-x for x in v) not in pos: pos.append(v)
det = lambda a,b,c: a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
print("a star of four vertices has bonds to", len(trans), "other stars; translations up to sign:", pos, "| index in the lattice of translations:", Fr(abs(det(*pos)),abs(det((-4,4,4),(4,-4,4),(4,4,-4)))))
def box(o, m=3):
    out = set()
    for n in itertools.product(range(m),repeat=3):
        v = [sum((n[i]+o[i]-2)*pos[i][k] for i in range(3)) for k in range(3)]; out |= {tuple(p[k]+v[k] for k in range(3)) for p in star}
    return out
def ring10(u, v):
    out = []
    def go(path):
        if len(path)==10:
            if u in N(path[-1]): out.append(path)
            return
        for q in N(path[-1]):
            if q not in path: go(path+[q])
    go([u,v]); return out
ed = lambda g: {frozenset((g[k],g[(k+1)%10])) for k in range(10)}
E0 = [(c0,q) for q in N(c0)]+[(p,q) for p in star[1:] for q in N(p) if q!=c0]
E0 = [e for k,e in enumerate(E0) if k<3 or cellkey(e[1]) in pos]
K = 0; only = True; ns = []
for u,v in E0:
    s = [ed(g) for g in ring10(u,v) if len({cellkey(p) for p in g})==4]; ns.append(len(s)); K = max(K,len(set().union(*s))); only = only and set.intersection(*s)=={frozenset((u,v))}
print("chains of a cell", len(E0), "| square rings through them", ns, "| K =", K, "| only this chain in common:", only)
def cyc(u, v, LX):                       # number of simple cycles by length, search cut by the Euclidean distance (each step has length sqrt 8)
    cnt = {}
    def go(p, vis, n):
        for q in N(p):
            if q==u:
                if n>=3: cnt[n] = cnt.get(n,0)+1
            elif q not in vis and n<LX and sum((a-b)**2 for a,b in zip(q,u))<=8*(LX-n)**2: vis.add(q); go(q,vis,n+1); vis.discard(q)
    go(v,{u,v},2); return cnt
C = [cyc(u,v,21) for u,v in E0]; print("simple cycles through a chain:", dict(sorted(C[0].items())), "| same for all:", all(c==C[0] for c in C))
X = box((0,0,0)); ch = lambda S: {frozenset((p,q)) for p in S for q in N(p)}
print("box: vertices", len(X), "chains", len(ch(X)))
st = {}
for o in itertools.product((-1,0,1),repeat=3):
    if o==(0,0,0): continue
    Y = box(tuple(2*k for k in o)); B = X&Y; A = X-Y; Z = Y-X; legs = {p:[q for q in N(p) if q not in B] for p in B}
    ok = max(map(len,legs.values()))<=2 and not any(q in Z for p in A for q in N(p))
    for T in (A,Z):
        near = [q for p in B for q in legs[p] if q in T]; ok = ok and len(near)==len(set(near)) and not any(r in near for q in near for r in N(q))
    m = sum(any(q in A for q in g) and any(q in Z for q in g) for g in legs.values()); key = (len(B),"kind M",m,"hypotheses",ok); st[key] = st.get(key,0)+1
print("overlaps:", dict(sorted(st.items())))
# cycle space of the box against its square rings, over F_2
inn = {e for e in ch(X) if e<=X}; idx = {e:i for i,e in enumerate(inn)}; seen = set(); piv = {}
for u,v in map(tuple,inn):
    for g in ring10(u,v):
        if set(g)<=X and len({cellkey(p) for p in g})==4: seen.add(frozenset(ed(g)))
for g in seen:
    m = sum(1<<idx[e] for e in g)
    while m:
        b = m.bit_length()
        if b in piv: m ^= piv[b]
        else: piv[b] = m; break
print("box: independent cycles", len(inn)-len(X)+1, "| square rings", len(seen), "of rank", len(piv))
# Psi(b) < b for l = 3, rounded upwards
getcontext().prec = 40; getcontext().rounding = ROUND_CEILING; b = D("0.001")
g = (D(3)/D(8)).sqrt()/2*(D("0.01")+K*b).exp()*(1+b)**K*(1+D(10)**-30); x = (2*g)**2
psi = sum(4*m*g**L for L,m in C[0].items())+x**11/(-(x-1))
print("b = 0.001, reserve 0.01, l = 3: Psi(b)/b <", round(psi/b+D("0.00005"),4), "| Psi(b) < b:", psi<b)
print("RESULT net_b done")
