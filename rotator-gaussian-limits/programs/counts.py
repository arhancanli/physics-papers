# Exact integer counts over ALL orientations and ALL matchings of random multigraphs with 4 to 6 vertices and at most 9 edges.
# Tests the counting statements of the paper: Lemma 3.2, the closed walks in Lemma 3.7, Lemma 4.1, the maps and counts in the proof of
# Proposition 4.2, Lemma 5.1, and the count of loops used in Step 7 of Section 6. Lines that begin with CONTROL are false statements and must fail.
# usage: counts.py SEED GRAPHS     (no numerical error: integers only)
import sys, random, itertools, time, resource, collections
seed, graphs = int(sys.argv[1]), int(sys.argv[2]); rnd = random.Random(seed); T0 = time.time()
fac = [1]
for i in range(1, 30): fac.append(fac[-1]*i)
def orient(S, nv):
    """all orientations grouped by divergence (out - in)"""
    D = collections.defaultdict(list)
    for bits in range(1 << len(S)):
        o = [(e if not bits >> i & 1 else (e[1], e[0])) for i, e in enumerate(S)]
        d = [0]*nv
        for a, b in o: d[a] += 1; d[b] -= 1
        D[tuple(d)].append(o)
    return D
def matchings(o, nv, free):
    """all matchings: nx[incoming edge] = outgoing edge, at every vertex not in free"""
    per = []
    for i in range(nv):
        I = [e for e in range(len(o)) if o[e][1] == i]; O = [e for e in range(len(o)) if o[e][0] == i]
        if i in free or not I or not O: per.append([()]); continue
        if len(I) <= len(O): per.append([tuple(zip(I, p)) for p in itertools.permutations(O, len(I))])
        else: per.append([tuple(zip(p, O)) for p in itertools.permutations(I, len(O))])
    for c in itertools.product(*per):
        nx = [None]*len(o)
        for part in c:
            for a, b in part: nx[a] = b
        yield nx
def strands(o, nx):
    """open strands (edge lists) and closed loops"""
    m = len(o); has = [False]*m
    for b in nx:
        if b is not None: has[b] = True
    seen = [False]*m; op = []; lo = []
    for e in range(m):
        if not has[e]:
            s = [e]; seen[e] = True
            while nx[s[-1]] is not None: s.append(nx[s[-1]]); seen[s[-1]] = True
            op.append(s)
    for e in range(m):
        if not seen[e]:
            s = [e]; seen[e] = True
            while nx[s[-1]] != e: s.append(nx[s[-1]]); seen[s[-1]] = True
            lo.append(s)
    return op, lo
def vseq(o, s): return [o[s[0]][0]] + [o[e][1] for e in s]
def vec(nv, pairs):
    d = [0]*nv
    for i, c in pairs: d[i] += c
    return tuple(d)
stat = collections.OrderedDict()
def rec(name, lhs, rhs):
    s = stat.setdefault(name, [0, 0, 0.0, 0])      # cases, nonzero, max ratio, violations
    s[0] += 1
    if lhs: s[1] += 1
    if lhs > rhs: s[3] += 1
    if rhs: s[2] = max(s[2], lhs/rhs)
    elif lhs: s[2] = float('inf')
def eq(name, lhs, rhs):
    s = stat.setdefault(name, [0, 0, 0.0, 0]); s[0] += 1
    if lhs or rhs: s[1] += 1
    if lhs != rhs: s[3] += 1; s[2] = max(s[2], (lhs/rhs if rhs else float('inf')))
def firstafter(seq, p, x):
    """p met, x not before p, x afterwards"""
    if p not in seq: return False
    i = seq.index(p); return x not in seq[:i] and x in seq[i:]
def Dn(o, op, lo, v, Q):
    for s in op:
        q = vseq(o, s)
        for i, a in enumerate(q):
            if a == v and any(b in Q for b in q[:i]) and any(b in Q for b in q[i+1:]): return True
    for s in lo:
        q = set(o[e][0] for e in s)
        if v in q and q & Q: return True
    return False
rounds = 0; goodall = 0
while rounds < graphs:
    nv = rnd.choice([4, 5, 5, 6, 6]); m = rnd.randint(nv-1, 8)
    allp = [(i, j) for i in range(nv) for j in range(i)]
    base = rnd.sample(allp, rnd.randint(min(nv-1, len(allp)), min(len(allp), nv+2)))
    S = [rnd.choice(base) for _ in range(m)]
    deg = [sum(i in e for e in S) for i in range(nv)]
    if max(deg) > 8: continue
    X, O, x, v = 0, 1, 2, 3; rest = list(range(4, nv))
    if deg[X] % 2 == 0 or deg[O] % 2 == 0 or any(deg[i] % 2 for i in range(2, nv)): 
        # need parity of X+O; try to repair by adding an edge
        odd = [i for i in range(nv) if deg[i] % 2 != (i < 2)]
        if len(odd) != 2 or len(S) >= 9: continue
        S.append(tuple(sorted(odd, reverse=True))); deg = [sum(i in e for e in S) for i in range(nv)]
    if min(deg) == 0 or max(deg) > 8: continue
    rounds += 1
    D = orient(S, nv); cnt = lambda pr: len(D.get(vec(nv, pr), ()))
    k = [(d+1)//2 for d in deg]                      # half degree, sources: max(in,out)
    M = 1
    for i in range(nv): M *= fac[k[i]]
    s0 = vec(nv, [(X, 1), (O, -1)])
    others = [i for i in range(nv) if i not in (X, O)]
    # geometry for Lemma 5.1 (a): Q = a set of vertices != X,O,x,v ;  for (b): ball B (contains v), dB = its vertices with an outside neighbour
    Qs = [set(c) for r in range(1, len(rest)+1) for c in itertools.combinations(rest, r)]
    Bs = [{v} | set(c) for r in range(0, len(rest)+1) for c in itertools.combinations(rest, r)]
    dB = {i: {p for p in B if any(p in e and (set(e)-{p}) and not (set(e)-{p}) <= B for e in S)} for i, B in enumerate(Bs)}
    Nm = collections.Counter(); NQ = collections.Counter(); NB = collections.Counter(); Nord = collections.Counter(); tot = 0
    for o in D.get(s0, ()):
        for nx in matchings(o, nv, ()):
            tot += 1
            op, lo = strands(o, nx); q = vseq(o, op[0]); sq = set(q)
            for a in others:
                if a in sq: Nm[a] += 1
            for p in others:
                for y in others:
                    if p != y and firstafter(q, p, y): Nord[p, y] += 1
            if x in sq and v in sq: Nm['xv'] += 1
            if x in sq:
                for i, Q in enumerate(Qs):
                    if Dn(o, op, lo, v, Q): NQ[i] += 1
                for i, B in enumerate(Bs):
                    idx = [j for j, a in enumerate(q) if a in B]
                    if idx and x not in q[:idx[0]+1] and x not in q[idx[-1]:]: NB[i] += 1
    eq('number of matchings', tot, M*len(D.get(s0, ())))
    for a in others: eq('Lemma 3.2 (equality)', Nm[a], M*cnt([(X, 1), (O, 1), (a, -2)]))
    for p in others:
        for y in others:
            if p != y:
                r = M*cnt([(X, 1), (O, -1), (p, -2), (y, 2)])
                rec('Lemma 4.1', Nord[p, y], r); rec('CONTROL Lemma 4.1, p and x exchanged', Nord[p, y], M*cnt([(X, 1), (O, -1), (p, 2), (y, -2)]))
    for i, Q in enumerate(Qs):
        A = Nm['xv']; Bq = sum(cnt([(X, 1), (O, 1), (x, -2), (v, -2), (q, 2)]) for q in Q)
        rec('Lemma 5.1 (a)', NQ[i], 2*A + 2*M*Bq); rec('CONTROL Lemma 5.1 (a), without the sum over q', NQ[i], 2*A)
        rec('CONTROL Lemma 5.1 (a), factor 1 at the sum', NQ[i], 2*A + M*Bq)
    for i, B in enumerate(Bs):
        d = dB[i]; s1 = sum(cnt([(X, 1), (O, 1), (p, -2), (q, -2), (x, 2)]) for p in d for q in d if p != q); s2 = sum(cnt([(X, 1), (O, 1), (q, -4), (x, 2)]) for q in d)
        rec('CONTROL Lemma 5.1 (b), without p = q', NB[i], M*s1); rec('CONTROL Lemma 5.1 (b), only p = q', NB[i], 4*M*s2); rec('Lemma 5.1 (b)', NB[i], M*s1+2*M*s2)
    # Lemma 4.1 with another vertex q left unmatched, s0 = X+O-2q, k starts at X and runs to the first unmatched vertex
    for q in rest[:1] + [v]:
        L = [i for i in others if i != q]; N2 = collections.Counter(); Mq = M//fac[k[q]]
        for o in D.get(vec(nv, [(X, 1), (O, 1), (q, -2)]), ()):
            for nx in matchings(o, nv, (q,)):
                op, lo = strands(o, nx); hasin = set(b for b in nx if b is not None)
                st = [s for s in op if o[s[0]][0] == X][0]; w = vseq(o, st)
                for p in L:
                    for y in L:
                        if p != y and firstafter(w, p, y): N2[p, y] += 1
        for p in L:
            for y in L:
                if p != y: rec('Lemma 4.1, one more vertex unmatched', N2[p, y], Mq*cnt([(X, 1), (O, 1), (q, -2), (p, -2), (y, 2)]))
    # Proposition 4.2 (d),(e): x=X, o=O, u = vertex 2 ; inner set contains O, outer set contains X
    u = 2
    if nv <= 5 and len(S) <= 8:
        for trial in range(1):
            mid = list(range(3, nv)); lab = {i: rnd.choice(['in', 'out', 'mid']) for i in mid}
            In = {O} | {i for i in mid if lab[i] == 'in'}; Out = {X} | {i for i in mid if lab[i] == 'out'}
            images = set(); n1 = 0; bad = 0; badc = 0; good = 0; A0 = D.get(s0, ())
            for a1 in A0:                                      # a' (matched off u)
                for nx in matchings(a1, nv, (u,)):
                    op, lo = strands(a1, nx); k1 = [s for s in op if a1[s[0]][0] == X and a1[s[0]] is not None and vseq(a1, s)[0] == X]
                    sx = [s for s in k1 if vseq(a1, s)[-1] == u and s[0] not in nx]
                    # strand from X: the open strand whose first edge leaves X and is not preceded
                    if len(sx) != 1: continue
                    sx = sx[0]; so = [s for s in op if vseq(a1, s)[-1] == O][0]
                    if vseq(a1, so)[0] != u: raise SystemExit('structure')
                    rev = [so] + [s for s in op + lo if s is not sx and s is not so and set(vseq(a1, s)) & In]
                    R = set(e for s in rev for e in s); a2 = [(e[1], e[0]) if i in R else e for i, e in enumerate(a1)]
                    nx2 = [None]*len(S)
                    for i, j in enumerate(nx):
                        if j is not None:
                            if i in R: nx2[j] = i
                            else: nx2[i] = j
                    n1 += 1; images.add((tuple(a2), tuple(nx2)))
                    op2, lo2 = strands(a2, nx2)
                    X2 = [s for s in op2 if vseq(a2, s)[0] == X][0]; O2 = [s for s in op2 if vseq(a2, s)[0] == O][0]
                    ok = not (set(vseq(a2, X2)) & In) and not (set(vseq(a2, O2)) & Out) and not any(set(vseq(a2, s)) & In and set(vseq(a2, s)) & Out for s in op2+lo2 if s is not X2 and s is not O2)
                    onlyo = [(e[1], e[0]) if i in so else e for i, e in enumerate(a1)]
                    if ok:
                        good += 1
                        for a in A0:
                            for i, e in enumerate(S):
                                r = a[i] == a1[i]; r1 = a[i] == a2[i]
                                if e[0] in In and e[1] in In and r == r1: bad += 1      # inside: r must be r2 (a != a'')
                                if (e[0] in Out or e[1] in Out) and r != r1: bad += 1
                                if e[0] in In and e[1] in In and r == (a[i] == onlyo[i]): badc += 1
            tgt = vec(nv, [(X, 1), (O, 1), (u, -2)]); Mu = M//fac[k[u]]
            eq('Prop. 4.2, reversal is one to one', len(images), n1); eq('Prop. 4.2, reversal is onto', n1, Mu*len(D.get(tgt, ())))
            eq('Prop. 4.2, r = r2 inside and r1 outside', bad, 0); eq('CONTROL Prop. 4.2, loops not reversed', badc, 0)
            goodall += good
            Bx = collections.Counter(); Bo = collections.Counter(); Bl = collections.Counter()
            for a2 in D.get(tgt, ()):
                for nx in matchings(a2, nv, (u,)):
                    op, lo = strands(a2, nx); sX = [s for s in op if vseq(a2, s)[0] == X][0]; sO = [s for s in op if vseq(a2, s)[0] == O][0]
                    a, b = set(vseq(a2, sX)), set(vseq(a2, sO)); LL = [set(vseq(a2, s)) for s in op+lo if s is not sX and s is not sO]
                    for w in mid:
                        if w in a: Bx[w] += 1
                        if w in b: Bo[w] += 1
                        for w2 in mid:
                            if w2 != w and any(w in l and w2 in l for l in LL): Bl[w, w2] += 1
            for w in mid:
                rec('Prop. 4.2, strand from x', Bx[w], 2*Mu*cnt([(X, 1), (O, -1), (w, -2), (u, 2)])); rec('Prop. 4.2, strand from o', Bo[w], 2*Mu*cnt([(O, 1), (X, -1), (w, -2), (u, 2)]))
                rec('CONTROL Prop. 4.2, strand from x, factor 1/2', Bx[w], .5*Mu*cnt([(X, 1), (O, -1), (w, -2), (u, 2)]))
                for w2 in mid:
                    if w2 != w:
                        c = Mu*cnt([(X, 1), (O, -1), (w, -2), (w2, 2)])
                        rec('Prop. 4.2, loops and arcs', 2*Bl[w, w2], (k[w]+1)*(k[w2]+1)*c); rec('CONTROL Prop. 4.2, loops without (k+1)(k+1)', Bl[w, w2], c)
    # sourceless currents on the same graph without the pair of odd vertices: closed walk from y to y (free start and free end at y), and loops
    E0 = [e for e in S if set(e) != {X, O}] if S.count((1, 0)) % 2 else None
    if E0 is None and nv <= 5: E0 = S+[(1, 0)] if len(S) < 9 else None
    if E0 is not None and 3 <= len(E0) <= 8:
        d0 = [sum(i in e for e in E0) for i in range(nv)]
        if not any(t % 2 for t in d0):
            D0 = orient(E0, nv); kk = [t//2 for t in d0]; M0 = 1; c0 = lambda pr: len(D0.get(vec(nv, pr), ()))
            for t in kk: M0 *= fac[t]
            y, others0 = rnd.randrange(nv), None; Nc = collections.Counter(); Nl = collections.Counter(); tc = 0
            for o in D0.get(tuple([0]*nv), ()):
                oo = list(o)+[(nv, y), (y, nv)]                  # nv = ghost vertex: free start and free end at y
                for nx in matchings(oo, nv+1, (nv,)):
                    tc += 1; e = len(o); w = set()
                    while nx[e] is not None: e = nx[e]; w.add(oo[e][0])
                    for a in range(nv):
                        if a != y and a in w: Nc[a] += 1
                for nx in matchings(o, nv, ()):
                    op, lo = strands(o, nx); L0 = [set(vseq(o, l)) for l in lo]
                    for a in range(nv):
                        for b in range(nv):
                            if a != b and any(a in l and b in l for l in L0): Nl[a, b] += 1
            eq('Lemma 3.7, closed walks: normalisation', tc, M0*(kk[y]+1)*c0([]))
            for a in range(nv):
                if a != y: eq('Lemma 3.7, closed walks (equality)', Nc[a], M0*(kk[y]+1)*c0([(y, 2), (a, -2)]))
                for b in range(nv):
                    if a != b: rec('Section 6, Step 7: loops', Nl[a, b], 2*M0*c0([(a, 2), (b, -2)])); rec('CONTROL Step 7, loops, factor 1', Nl[a, b], M0*c0([(a, 2), (b, -2)]))
    if rounds % 50 == 0 and resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20 > 280: print('memory'); break
print('seed', seed, 'graphs', rounds, 'good configurations in Prop. 4.2', goodall, 'seconds', round(time.time()-T0), 'peak MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss >> 20)
for n, s in stat.items(): print('%-46s cases %7d nonzero %7d largest left/right %.4g violations %d' % (n, s[0], s[1], s[2], s[3]))
good = all((s[3] > 0) == n.startswith('CONTROL') for n, s in stat.items()) and goodall > 0 and all(s[1] > 0 for n, s in stat.items() if 'r = r2' not in n)
print('RESULT ok: no violation, and all %d controls fail' % sum(n.startswith('CONTROL') for n in stat) if good else 'RESULT BAD')
