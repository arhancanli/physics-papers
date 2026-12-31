# Lemma 3.2 and Lemma 5.2 as identities and inequalities of POWER SERIES in the coupling, exact rational numbers, order by order (no error from a cut).
# Left sides: enumeration of pairs of currents (r1: X -> v, r2: v -> O) and of all matchings of a = r1+r2 at every vertex.
# Right sides: from the spins, as Laurent polynomials H^k/k!.  Lines marked "control" are false statements and must fail.   usage: series.py T   (T = largest number of edges)
import sys, itertools, resource, time, collections, math
from fractions import Fraction as Fr
T = int(sys.argv[1]); t0 = time.time()
def currents(E, nv, div, T):
    """dict order -> list of (n on oriented edges) with out-in = div; oriented edges 2j: e, 2j+1: reversed"""
    out = collections.defaultdict(list); m = len(E); last = [max([j for j in range(m) if i in E[j]] or [-1]) for i in range(nv)]
    def go(j, d, n, tot):
        for i in range(nv):
            if last[i] < j and d[i] != div[i]: return
        if j == m: out[tot].append(tuple(n)); return
        a, b = E[j]
        for p in range(T-tot+1):
            for q in range(T-tot-p+1):
                e = list(d); e[a] += p-q; e[b] += q-p; go(j+1, e, n+[p, q], tot+p+q)
    go(0, [0]*nv, [], 0); return out
def expand(E, n):
    o = []
    for j, (a, b) in enumerate(E): o += [(a, b)]*n[2*j]+[(b, a)]*n[2*j+1]
    return o
def matchings(o, nv):
    per = []
    for i in range(nv):
        I = [e for e in range(len(o)) if o[e][1] == i]; O = [e for e in range(len(o)) if o[e][0] == i]
        if not I or not O: per.append([()])
        elif len(I) <= len(O): per.append([tuple(zip(I, p)) for p in itertools.permutations(O, len(I))])
        else: per.append([tuple(zip(p, O)) for p in itertools.permutations(I, len(O))])
    for c in itertools.product(*per):
        nx = [None]*len(o)
        for part in c:
            for a, b in part: nx[a] = b
        yield nx
def trace(o, nx, X):
    has = set(b for b in nx if b is not None); st = [e for e in range(len(o)) if e not in has and o[e][0] == X]
    s = [st[0]]
    while nx[s[-1]] is not None: s.append(nx[s[-1]])
    left = set(range(len(o)))-set(s); lo = []
    while left:
        e = min(left); c = [e]
        while nx[c[-1]] != e: c.append(nx[c[-1]])
        left -= set(c); lo.append(set(o[i][0] for i in c))
    return [o[s[0]][0]]+[o[e][1] for e in s], lo
class Spins:
    def __init__(self, E, c, nv, T):
        self.H = []; p = {tuple([0]*nv): Fr(1)}; self.nv = nv
        for k in range(T+1):
            self.H.append(p); q = collections.defaultdict(Fr)
            for z, x in p.items():
                for (a, b), g in zip(E, c):
                    for s in (1, -1):
                        y = list(z); y[a] += s; y[b] -= s; q[tuple(y)] += x*g/2/(k+1)
            p = dict(q)
    def Z(self, d): d = tuple(d); return [h.get(d, Fr(0)) for h in self.H]
def mul(A, B, T): return [sum(A[i]*B[k-i] for i in range(k+1)) for k in range(T+1)]
def add(*L): return [sum(t) for t in zip(*L)]
def d(nv, *pr):
    z = [0]*nv
    for i, c in pr: z[i] += c
    return z
MODELS = [('4 vertices, 5 edges', 4, [(0, 3), (3, 1), (3, 2), (0, 2), (2, 1)], [1, 1, 1, 1, 1], None),
          ('4 vertices, unequal', 4, [(0, 3), (3, 1), (3, 2), (0, 2), (2, 1)], [3, 1, 2, 1, 2], None),
          ('3 vertices + x pendant ring', 4, [(0, 3), (3, 1), (0, 1), (3, 2), (0, 2)], [1, 2, 1, 3, 1], None),
          ('5 vertices, q between', 5, [(0, 4), (1, 4), (4, 3), (4, 2), (0, 2), (2, 1)], [1, 1, 2, 1, 1, 1], ({4}, {3, 4})),
          ('5 vertices, two gates', 5, [(0, 4), (4, 3), (3, 1), (3, 2), (4, 2), (2, 1)], [1, 2, 1, 1, 1, 2], ({4}, {3, 4}))]
X, O, x, v = 0, 1, 2, 3; tot = collections.OrderedDict(); allbad = 0; controls = {}
def report(model, name, kind, L, R):
    global allbad, controls
    if kind == '=': bad = sum(a != b for a, b in zip(L, R)); extra = ''
    else:
        bad = sum(a > b for a, b in zip(L, R)); extra = 'largest left/right by order %.4f' % max([float(a/b) for a, b in zip(L, R) if b] or [0])
    if kind != 'control': allbad += bad
    else: controls.setdefault(name, []).append(bad)
    print('  %-52s %s orders with nonzero left %d, wrong orders %d %s' % (name, kind, sum(a != 0 for a in L), bad, extra))
for name, nv, E, c, geo in MODELS:
    sp = Spins(E, c, nv, T); print(name, 'cut', T, 'edges', flush=True)
    # single current, Lemma 3.2: G P(w meets a) Z0 = Z_{X+O-2a}
    C = currents(E, nv, d(nv, (X, 1), (O, -1)), T); L = {a: [Fr(0)]*(T+1) for a in range(2, nv)}; norm = [Fr(0)]*(T+1); ends = {}
    for K, l in C.items():
        for n in l:
            w = Fr(1)
            for j, g in enumerate(c): w *= Fr(g, 2)**(n[2*j]+n[2*j+1])/math.factorial(n[2*j])/math.factorial(n[2*j+1])
            o = expand(E, n); M = 0; N = collections.Counter()
            for nx in matchings(o, nv):
                M += 1; q, lo = trace(o, nx, X)
                for a in set(q): N[a] += 1
            norm[K] += w
            for a in L: L[a][K] += w*Fr(N[a], M)
    report(name, 'current representation Z_{X-O}', '=', norm, sp.Z(d(nv, (X, 1), (O, -1))))
    for a in L: report(name, 'Lemma 3.2, vertex %d' % a, '=', L[a], sp.Z(d(nv, (X, 1), (O, 1), (a, -2))))
    # the sum a = r1 + r2
    A = collections.defaultdict(Fr); c1 = currents(E, nv, d(nv, (X, 1), (v, -1)), T-1); c2 = currents(E, nv, d(nv, (v, 1), (O, -1)), T-1)
    def wt(n):
        w = Fr(1)
        for j, g in enumerate(c): w *= Fr(g, 2)**(n[2*j]+n[2*j+1])/math.factorial(n[2*j])/math.factorial(n[2*j+1])
        return w
    w1 = {K: [(n, wt(n)) for n in l] for K, l in c1.items()}; w2 = {K: [(n, wt(n)) for n in l] for K, l in c2.items()}
    for K1, l1 in w1.items():
        for K2, l2 in w2.items():
            if K1+K2 <= T:
                for n1, a1 in l1:
                    for n2, a2 in l2: A[tuple(p+q for p, q in zip(n1, n2))] += a1*a2
    ev = collections.defaultdict(lambda: [Fr(0)]*(T+1))
    if geo: Q, B = geo; dB = {p for p in B if any(p in e and not (set(e)-{p}) <= B for e in E)}
    for n, w in A.items():
        K = sum(n); o = expand(E, n); M = 0; N = collections.Counter()
        for nx in matchings(o, nv):
            M += 1; q, lo = trace(o, nx, X); s = set(q)
            for a in range(2, nv): N['meets', a] += a in s
            for a in range(2, nv):
                for b in range(2, a): N['both', b, a] += (a in s and b in s)
            if geo and x in s:
                D = any(v in l and l & Q for l in lo) or any(z == v and set(q[:i]) & Q and set(q[i+1:]) & Q for i, z in enumerate(q)); N['Dn'] += D
                idx = [i for i, z in enumerate(q) if z in B]; N['inner'] += bool(idx) and x not in q[:idx[0]+1] and x not in q[idx[-1]:]
        ev['1'][K] += w
        for k in N: ev[k][K] += w*Fr(N[k], M)
    Z = lambda *pr: sp.Z(d(nv, *pr)); m = lambda P, R: mul(P, R, T)
    report(name, 'mass of Pi: Z_{X-v} Z_{v-O}', '=', ev['1'], m(Z((X, 1), (v, -1)), Z((v, 1), (O, -1))))
    report(name, 'Lemma 5.2 (i)', '=', ev['meets', v], m(Z((X, 1), (O, 1), (v, -2)), Z()))
    for a in range(2, nv):
        if a != v: report(name, 'Lemma 5.2 (ii) vertex %d' % a, '=', ev['meets', a], m(Z((X, 1), (O, 1), (v, -1), (a, -1)), Z((v, 1), (a, -1))))
    report(name, '(ii) with V in place of S', 'control', ev['meets', x], m(Z((X, 1), (O, 1), (v, -2)), Z((v, 1), (x, -1))))
    iii = add(m(Z((X, 1), (x, -1)), Z((O, 1), (x, 1), (v, -2))), m(Z((O, 1), (x, -1)), Z((X, 1), (x, 1), (v, -2))))
    report(name, 'Lemma 5.2 (iii)', '<=', ev['both', x, v], iii); report(name, '(iii) half of the right side', 'control', ev['both', x, v], [t/2 for t in iii])
    for a in range(2, nv):
        for b in range(2, a):
            iv = add(m(Z((X, 1), (b, 1), (v, -1), (a, -1)), Z((O, 1), (a, 1), (v, -1), (b, -1))), m(Z((X, 1), (a, 1), (v, -1), (b, -1)), Z((O, 1), (b, 1), (v, -1), (a, -1))))
            report(name, 'Lemma 5.2 (iv) vertices %d %d' % (b, a), '<=', ev['both', b, a], iv)
    if geo:
        s5 = [Fr(0)]*(T+1)
        for q in Q: s5 = add(s5, m(Z((x, 1), (q, -1)), Z((X, 1), (O, 1), (q, 1), (v, -2), (x, -1))))
        report(name, 'Lemma 5.2 (v)', '<=', ev['Dn'], add([2*t for t in ev['both', x, v]], [2*t for t in s5])); report(name, '(v) without the sum over q', 'control', ev['Dn'], [2*t for t in ev['both', x, v]])
        s6 = [Fr(0)]*(T+1)
        for p in dB:
            for q in dB: s6 = add(s6, m(Z((p, 1), (q, 1), (v, -1), (x, -1)), Z((X, 1), (O, 1), (x, 1), (v, -1), (p, -1), (q, -1))))
        report(name, 'Lemma 5.2 (vi)', '<=', ev['inner'], [2*t for t in s6]); report(name, '(vi) a quarter of the sum', 'control', ev['inner'], [t/4 for t in s6])
    # what a cut costs in floating point: relative missing mass of (ii) at cut T-2 and T, by coupling
    R = m(Z((X, 1), (O, 1), (v, -1), (x, -1)), Z((v, 1), (x, -1)))
    print('  share of the last two orders in the right side of (ii):', ' '.join('b=%.1f: %.1e' % (b, float(sum(R[k]*Fr(b)**k for k in (T-1, T))/sum(R[k]*Fr(b)**k for k in range(T+1)))) for b in (.1, .3, .6, 1.)), flush=True)
    if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20 > 280: print('memory'); break
print('false statements (controls): on how many of the graphs each one fails:', {k: '%d of %d' % (sum(c > 0 for c in v), len(v)) for k, v in controls.items()})
print( 'seconds', round(time.time()-t0), 'peak MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss >> 20)
print('RESULT ok: no wrong order, and each of the 4 controls fails' if allbad == 0 and len(controls) == 4 and all(any(v) for v in controls.values()) else 'RESULT BAD')
