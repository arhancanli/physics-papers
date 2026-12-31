# (1) The key step of Proposition 4.2 for ONE current and for TWO currents with a common end v (joint matchings at v and at X): exact rational numbers, order by
#     order in the coupling, from the laws of the currents alone; the reversal map does not occur in this program.
# (2) Lemma 3.7 (also with u = y), Lemma 3.8 and the tree bound from the laws of the walks (floating point, small coupling).
# Lines with CONTROL are false statements and must fail.   usage: laws.py T1 T2
import sys, itertools, collections, math, resource, time
from fractions import Fraction as Fr
T1, T2 = int(sys.argv[1]), int(sys.argv[2]); t0 = time.time()
def currents(E, nv, div, T):
    out = collections.defaultdict(list); m = len(E); last = [max([j for j in range(m) if i in E[j]] or [-1]) for i in range(nv)]
    def go(j, d, n, tot):
        for i in range(nv):
            if last[i] < j and d[i] != div[i]: return
        if sum(abs(d[i]-div[i]) for i in range(nv)) > 2*(T-tot): return
        if j == m: out[tot].append(tuple(n)); return
        a, b = E[j]
        for p in range(T-tot+1):
            for q in range(T-tot-p+1):
                e = list(d); e[a] += p-q; e[b] += q-p; go(j+1, e, n+[p, q], tot+p+q)
    go(0, [0]*nv, [], 0); return out
def wt(n, c):
    w = Fr(1)
    for j, g in enumerate(c): w *= Fr(g, 2)**(n[2*j]+n[2*j+1])/math.factorial(n[2*j])/math.factorial(n[2*j+1])
    return w
def expand(E, n): return [e for j, (a, b) in enumerate(E) for e in [(a, b)]*n[2*j]+[(b, a)]*n[2*j+1]]
rev = lambda n: tuple(n[i ^ 1] for i in range(len(n))); plus = lambda a, b: tuple(p+q for p, q in zip(a, b))
def matchings(o, nv, free=()):
    per = []
    for i in range(nv):
        I = [e for e in range(len(o)) if o[e][1] == i]; O = [e for e in range(len(o)) if o[e][0] == i]
        if i in free or not I or not O: per.append([()])
        elif len(I) <= len(O): per.append([tuple(zip(I, p)) for p in itertools.permutations(O, len(I))])
        else: per.append([tuple(zip(p, O)) for p in itertools.permutations(I, len(O))])
    for c in itertools.product(*per):
        nx = [None]*len(o)
        for part in c:
            for a, b in part: nx[a] = b
        yield nx
def pieces(o, nx):
    has = set(b for b in nx if b is not None); left = set(range(len(o))); op = []; lo = []
    for e in range(len(o)):
        if e not in has:
            s = [e]
            while nx[s[-1]] is not None: s.append(nx[s[-1]])
            left -= set(s); op.append([o[e][0]]+[o[i][1] for i in s])
    while left:
        e = min(left); s = [e]
        while nx[s[-1]] != e: s.append(nx[s[-1]])
        left -= set(s); lo.append([o[i][0] for i in s])
    return op, lo
def unit(nv, *pr):
    z = [0]*nv
    for i, c in pr: z[i] += c
    return z
# ---------- (1)
v, p, q, u, X, O = range(6)
E = [(v, p), (v, q), (p, q), (p, u), (q, u), (u, X), (u, O), (X, O), (p, X)]; c = [1, 2, 1, 1, 1, 1, 1, 1, 1]; nv = 6; In = {v, p, q}; Out = {X, O}
ein = [j for j, e in enumerate(E) if set(e) <= In]; eout = [j for j, e in enumerate(E) if set(e) & Out]
rin = lambda n: tuple(n[2*j+s] for j in ein for s in (0, 1)); rout = lambda n: tuple(n[2*j+s] for j in eout for s in (0, 1))
def laws(src, dst):
    """L: law of (r inside, r outside) weighted with 1(k meets u); R: product law; B: mass of the bad event; W: wrong product (pieces exchanged)"""
    L, R, W = [collections.defaultdict(Fr) for _ in range(3)]; B = [Fr(0)]*(T1+1); far = src if src != v else dst
    A = currents(E, nv, unit(nv, (src, 1), (dst, -1)), T1); N = currents(E, nv, unit(nv), T1)
    for K1, l1 in A.items():
        for K2, l2 in N.items():
            if K1+K2 > T1: continue
            for r in l1:
                for m in l2:
                    o = expand(E, plus(r, rev(m))); M = h = 0
                    for nx in matchings(o, nv):
                        M += 1; op, lo = pieces(o, nx); h += u in op[0]
                    if h: L[K1+K2, rin(r), rout(r)] += wt(r, c)*wt(m, c)*Fr(h, M)
    A = currents(E, nv, unit(nv, (src, 1), (u, -1)), T1); N = currents(E, nv, unit(nv, (u, 1), (dst, -1)), T1)
    for K1, l1 in A.items():
        for K2, l2 in N.items():
            if K1+K2 > T1: continue
            for r1 in l1:
                for r2 in l2:
                    w = wt(r1, c)*wt(r2, c); near, fr = (r1, r2) if src == v else (r2, r1)
                    R[K1+K2, rin(near), rout(fr)] += w; W[K1+K2, rin(fr), rout(near)] += w
                    o = expand(E, plus(r1, rev(r2))); M = bad = 0
                    for nx in matchings(o, nv, (u,)):
                        M += 1; op, lo = pieces(o, nx); b = False
                        for s in op:
                            t = set(s)
                            if s[0] == far: b |= bool(t & In)
                            elif s[0] == v: b |= bool(t & Out)
                            else: b |= bool(t & In and t & Out)
                        for s in lo: b |= bool(set(s) & In and set(s) & Out)
                        bad += b
                    B[K1+K2] += w*Fr(bad, M)
    return L, R, B, W
def byorder(D): 
    s = [Fr(0)]*(T1+1)
    for k, w in D.items(): s[k[0]] += w
    return s
print('graph with 6 vertices and 9 edges, |r|+|r~| <=', T1); D1 = laws(X, v); D2 = laws(v, O); viol = 0; ctrl = 0
for name, (L, R, B, W) in (('X->v', D1), ('v->O', D2)):
    l, r = byorder(L), byorder(R)
    tv = [sum(abs(L.get(k, 0)-R.get(k, 0)) for k in set(L) | set(R) if k[0] == K) for K in range(T1+1)]; tw = [sum(abs(L.get(k, 0)-W.get(k, 0)) for k in set(L) | set(W) if k[0] == K) for K in range(T1+1)]
    viol += l != r; viol += any(a > 2*b for a, b in zip(tv, B))
    ctrl += any(a > 2*b for a, b in zip(tw, B))
    print(' current', name, 'P(k meets u) = a(u) by order:', l == r, '| sum|L-R|/(2 bad):', [round(float(a/(2*b)), 3) if b else (0 if a == 0 else 'VIOLATION') for a, b in zip(tv, B)], '| share of bad', [round(float(b/a), 3) if a else 0 for a, b in zip(r, B)], '| CONTROL pieces exchanged', [round(float(a/(2*b)), 2) if b else float(a) for a, b in zip(tw, B)])
memo = {}
def joint(kind, A1, A2):
    """joint matching of a = r1+r2 at v (inside) or at X (outside): probability that p->v is followed by v->q ; that the free start at X goes to u"""
    if (kind, A1, A2) in memo: return memo[kind, A1, A2]
    s = plus(A1, A2); jl = ein if kind == 'in' else eout; n = [0]*(2*len(E))
    for i, j in enumerate(jl): n[2*j], n[2*j+1] = s[2*i], s[2*i+1]
    o = expand(E, n); keep = v if kind == 'in' else X; M = h = 0
    for nx in matchings(o, nv, [i for i in range(nv) if i != keep]):
        M += 1
        if kind == 'in': h += any(nx[e] is not None and o[e] == (p, v) and o[nx[e]] == (v, q) for e in range(len(o)))
        else:
            has = set(nx); h += any(o[e] == (X, u) and e not in has for e in range(len(o)))
    memo[kind, A1, A2] = Fr(h, M); return memo[kind, A1, A2]
top = 2*T1; cutp = min(k[0] for k in D1[1])+T1         # orders complete up to: smallest order of one + T1
def pairsum(P1, P2):
    s = [Fr(0)]*(cutp+1)
    for (K1, i1, o1), a in P1.items():
        for (K2, i2, o2), b in P2.items():
            if K1+K2 <= cutp and a and b: s[K1+K2] += a*b*joint('in', i1, i2)*joint('out', o1, o2)
    return s
ll = pairsum(D1[0], D2[0]); rr = pairsum(D1[1], D2[1]); r1, r2 = byorder(D1[1]), byorder(D2[1])
bb = [sum(D1[2][i]*r2[K-i]+r1[i]*D2[2][K-i] for i in range(max(0, K-T1), min(T1, K)+1)) for K in range(cutp+1)]
viol += any(abs(a-b) > e for a, b, e in zip(ll, rr, bb))
print(' TWO currents, joint matchings at v and X: |E(11EF)-product| / (mass of bad), orders 0 ..', cutp, [round(float(abs(a-b)/e), 4) if e else float(abs(a-b)) for a, b, e in zip(ll, rr, bb)], 'value', [round(float(a), 4) for a in ll])
ww = pairsum(D1[3], D2[3]); ctrl += any(abs(a-b) > e for a, b, e in zip(ll, ww, bb)); print(' CONTROL pieces exchanged: |difference|/bad', [round(float(abs(a-b)/e), 4) if e else float(abs(a-b)) for a, b, e in zip(ll, ww, bb)])
print('part 1 violations', viol, 'controls that fail', ctrl, 'of 3', 'seconds', round(time.time()-t0), 'peak MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss >> 20, flush=True)
# ---------- (2)
res = collections.OrderedDict()
def rec(n, l, r):
    s = res.setdefault(n, [0, 9e9, 0]); s[0] += 1
    if l > 1e-7: s[1] = min(s[1], r/l); s[2] += l > r*(1+3e-4)
for E2, c2, b in (([(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)], [1, 1, 1, 1, 1], .25), ([(0, 1), (1, 2), (2, 3), (1, 3)], [1, 2, 1, 1], .25)):
    n2 = 4; Zs = {}
    def Z(div):
        div = tuple(div)
        if div not in Zs: Zs[div] = sum(float(wt(n, c2))*b**K for K, l in currents(E2, n2, div, T2+2).items() for n in l)
        return Zs[div]
    Z0 = Z([0]*4); G = lambda i, j: Z(unit(4, (i, 1), (j, -1)))/Z0; law = {}
    for x in range(4):
        for y in range(4):
            D = collections.defaultdict(float)
            if x == y: D[(x,)] = 1.; law[x, y] = D; continue
            for K, l in currents(E2, n2, unit(4, (x, 1), (y, -1)), T2).items():
                for n in l:
                    o = expand(E2, n); P = collections.Counter(); M = 0
                    for nx in matchings(o, n2): M += 1; op, lo = pieces(o, nx); P[tuple(op[0])] += 1
                    for s, h in P.items(): D[s] += float(wt(n, c2))*b**K*h/M/Z0
            law[x, y] = D
    for x in range(4):
        for y in range(4):
            for a in range(4):
                for d in range(4):
                    if a != d and x != y:
                        l = sum(w for s, w in law[x, y].items() if a in s and d in s[s.index(a)+1:]); r = G(x, a)*G(a, d)*G(d, y)
                        rec('Lemma 3.7'+(' with u = y' if a == y else ''), l, r); rec('CONTROL Lemma 3.7, 0.4 of the right side', l, .4*r)
    first = lambda s, a: s[:s.index(a)+1]
    fl = {}
    for x in range(4):
        for a in range(4):
            D = collections.defaultdict(float)
            for s, w in law[x, a].items(): D[first(s, a)] += w
            fl[x, a] = D
    small = lambda D: [(frozenset(s), w) for s, w in D.items()]
    def grp(D):
        g = collections.defaultdict(float)
        for s, w in D.items(): g[frozenset(s)] += w
        return g
    for x, y, z, t in itertools.product(range(4), repeat=4):
        l = sum(w*w2 for s, w in grp(law[x, y]).items() for s2, w2 in grp(law[z, t]).items() if s & s2); r = 0
        for a in range(4):
            Qv = G(x, a)*G(z, a) if a in (x, z) else sum(w*w2 for s, w in grp(fl[x, a]).items() for s2, w2 in grp(fl[z, a]).items() if s & s2 == {a})
            r += G(a, y)*G(a, t)*Qv
        rec('Lemma 3.8', l, r); rec('CONTROL Lemma 3.8, half', l, r/2)
        if len({x, y, z, t}) == 4:
            U = Z(unit(4, (x, 1), (z, 1), (y, -1), (t, -1)))/Z0-G(x, y)*G(z, t)-G(x, t)*G(z, y); l2 = sum(w*w2 for s, w in grp(law[x, t]).items() for s2, w2 in grp(law[z, y]).items() if s & s2)
            rec('tree bound (Lemma 3.6)', -U, l+l2); rec('U4 <= 0', max(U, 0)+1e-3, 1e-3)
print('part 2 seconds', round(time.time()-t0), 'peak MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss >> 20)
for n, s in res.items(): print('%-45s cases %5d smallest right/left %.5f violations %d' % (n, *s))
good = viol == 0 and ctrl == 3 and all((s[2] > 0) == n.startswith('CONTROL') for n, s in res.items())
print('RESULT ok: no violation, and all controls fail' if good else 'RESULT BAD')
