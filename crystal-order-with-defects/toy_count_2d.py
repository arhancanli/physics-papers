#!/usr/bin/env python3
"""Second brute-force test of the counting step, now in two dimensions, where polymers have real holes; and the filling (4.1) on the fcc lattice itself.
Labels: triangular lattice on the torus (Z/N)^2 with the bonds +-(1,0), +-(0,1), +-(1,-1); cells: the triangles. Space: the finer grid of step 1/6.
A finite set P of allowed positions: most sites have one position that is always taken, some sites have none (fixed empty sites), and the VARIABLE sites
have one to three positions, every subset of which is allowed (empty, one, two, three particles at one site). All subsets are listed.
A particle is good if each of the 7 sites around it (itself included) has exactly one particle and the displacements differ by at most 2. Defects: the other
particles and the empty sites. Groups: components of defects under neighbourhood. Hot cell: all vertices good, displacements differ by 2; quiet: by at most 1.
Atoms: groups, hot cells. E_A: their labels, and every ball of radius RAD[k] with k >= 2 atoms in it (monotone, not additive). I'_A: distance <= r1 from E_A;
filling of holes; X_A = labels at distance <= 2 from I_A. The additive constant of zeta is fixed by a far label, so each X must be produced exactly ONCE.
Weights: a rational activity for each position, a rational factor for pairs at one site, and for each pair at neighbouring sites a factor 1/2 of which (as an
exponent) belongs to each of the two cells at the bond, as the shares in Section 2.4. Polymer side: K_I(v) from u next to I only."""
import sys, itertools, random, time, resource
from fractions import Fraction as Fr
from functools import lru_cache
S6 = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]                          # in cyclic order; consecutive ones span the 6 cells at a site
def guard():
    if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss > 95e6: print('STOPPED: more than 95 MB'); sys.exit(76)
def injections(c):
    """number of ways to choose different elements, one from each set in the list c"""
    f = {0: 1}
    for p in set().union(*c) if c else ():
        g = dict(f)
        for m, v in f.items():
            for i, s in enumerate(c):
                if p in s and not m >> i & 1: g[m | 1 << i] = g.get(m | 1 << i, 0)+v
        f = g
    return f.get((1 << len(c))-1, 0)
def partitions(s):
    if not s: yield []; return
    a, rest = s[0], s[1:]
    for p in partitions(rest):
        yield [[a]]+p
        for i in range(len(p)): yield p[:i]+[[a]+p[i]]+p[i+1:]
H = {0: Fr(1), 1: Fr(3, 5), 2: Fr(2, 7), 3: Fr(1, 9)}                              # factor of a pair at neighbouring sites, per cell
class Toy:
    def __init__(t, N, var, empty, RAD, r1, rs, J, variant):
        t.N, t.var, t.empty, t.RAD, t.r1, t.rs, t.J, t.variant = N, var, set(empty), RAD, r1, rs, J, variant
        t.act = {(s, d): Fr(5+3*i+d, 11+i) for i, s in enumerate(sorted(var)) for d in var[s]}
        t.sites = [(x, y) for x in range(N) for y in range(N)]
        t.IA = lru_cache(None)(t._IA); t.irr = lru_cache(None)(t._irr); t.cells_of = lru_cache(None)(t._cells_of); t.fin = lru_cache(None)(t._fin)
        t.act_cells = sorted({c for s in var for c in t.cells(s)}); t.near = {b for s in list(var)+list(empty) for b in t.ball(s, 2)}
    def add(t, a, b): return ((a[0]+b[0]) % t.N, (a[1]+b[1]) % t.N)
    def dist(t, a, b):
        r = 99
        for i in (0, t.N):
            for j in (0, t.N):
                x, y = (a[0]-b[0]) % t.N-i, (a[1]-b[1]) % t.N-j; r = min(r, max(abs(x), abs(y), abs(x+y)))
        return r
    def ball(t, s, r):
        out = {s}
        for _ in range(r): out |= {t.add(a, b) for a in out for b in S6}
        return out
    def cells(t, s): return [tuple(sorted((s, t.add(s, S6[i]), t.add(s, S6[(i+1) % 6])))) for i in range(6)]
    def _cells_of(t, I): return frozenset(c for l in I for c in t.cells(l))
    def fill(t, I): return I | {l for a in I for l in map(lambda b: t.add(a, b), S6) if l not in I and all(any(v in I for v in c) for c in t.cells(l))}
    def _IA(t, A):
        E = set().union(*A) if A else set(); cen = [min(a, key=lambda s: (max(t.dist(s, b) for b in a), s)) for a in A]
        for k in range(2, len(t.RAD)):
            if len(A) >= k:
                for z in {b for c in cen for b in t.ball(c, t.RAD[k])}:
                    if sum(t.dist(z, c) <= t.RAD[k] for c in cen) >= k: E |= t.ball(z, t.RAD[k])
        I = set().union(*(t.ball(l, t.r1) for l in E)) if A else set()
        if t.variant != 'OLD2': I = t.fill(I)
        return frozenset(I), frozenset(b for l in I for b in t.ball(l, 2))
    def far(t, X, Y): return all(t.dist(a, b) > t.rs for a in X for b in Y)
    def sep(t, P): X = [t.IA(tuple(sorted(p, key=sorted)))[1] for p in P]; return all(t.far(X[i], X[j]) for i in range(len(X)) for j in range(i))
    def _fin(t, A):
        """finest separated partition: join blocks as long as two of them are not far; compared with all partitions if there are at most 4 atoms"""
        P = [[a] for a in A]
        while True:
            q = next(((i, j) for i in range(len(P)) for j in range(i) if not t.sep([P[i], P[j]])), None)
            if q is None: break
            P[q[1]] += P[q[0]]; del P[q[0]]
        if len(A) <= 4:
            Q = max((Q for Q in partitions(list(A)) if t.sep(Q)), key=len); assert {frozenset(p) for p in P} == {frozenset(p) for p in Q}
        return P
    def _irr(t, A):
        if t.variant == 'OLD1':                                                   # only: X_A is connected with steps <= rs (>= 1)
            X = set(t.IA(A)[1]); c = {X.pop()}; todo = list(c)
            while todo:
                a = todo.pop(); n = {b for b in X if t.dist(a, b) <= max(1, t.rs)}; X -= n; todo += n
            return not X
        return len(t.fin(A)) == 1
    def occ(t, X, s): return X[s] if s in X else (() if s in t.empty else (0,))
    def atoms(t, occ, region):
        """atoms made of the particles and empty sites in region; occ(site) = displacements there"""
        good = {}
        def g(s):
            if s not in good:
                o = [occ(s)]+[occ(t.add(s, b)) for b in S6]; good[s] = all(len(x) == 1 for x in o) and all(abs(x[0]-o[0][0]) <= 2 for x in o)
            return good[s]
        bad = {s for s in region if not g(s)}; out = []; left = set(bad)
        while left:
            c = {left.pop()}; todo = list(c)
            while todo:
                a = todo.pop(); n = {t.add(a, b) for b in S6} & left; left -= n; c |= n; todo += n
            out.append(frozenset(c))
        for c in {c for s in region for c in t.cells(s)}:
            if all(v in region and v not in bad for v in c):
                d = [occ(v)[0] for v in c]
                if max(d)-min(d) == 2: out.append(frozenset(c))
        return tuple(sorted(out, key=sorted)), bad
    def cellw(t, occ, cells):
        w = Fr(1)
        for c in cells:
            for a, b in itertools.combinations(c, 2):
                for x in occ(a):
                    for y in occ(b): w *= H[abs(x-y)]
        return w
    def sitew(t, s, o):
        w = Fr(1)
        for d in o: w *= t.act.get((s, d), 1)
        return w*Fr(4, 9)**(len(o)*(len(o)-1)//2)
    def configs(t):
        vs = sorted(t.var)
        for ch in itertools.product(*[[c for k in range(len(t.var[s])+1) for c in itertools.combinations(t.var[s], k)] for s in vs]): yield dict(zip(vs, ch))
    def direct(t):
        D = {}; t.cand = set()
        for X in t.configs():
            oc = lambda s: t.occ(X, s); A, _ = t.atoms(oc, t.near); w = t.cellw(oc, t.act_cells)
            for s in t.var: w *= t.sitew(s, X[s])
            D[tuple(X[s] for s in sorted(t.var))] = w
            for k in range(1, len(A)+1):
                for a in itertools.combinations(A, k):
                    if t.irr(a): t.cand.add(t.IA(a)[0])
        return D
    def polymer(t):
        vs = sorted(t.var); C = sorted(t.cand, key=lambda I: (len(I), sorted(I))); mult = {}; Z = Fr(0); fam = 0; most = 0; holes = 0
        plus = [frozenset(b for l in I for b in t.ball(l, 2)) for I in C]
        inner = [t.fill(set(I))-I for I in C]                                      # labels in the interior of N_I that are not in I (none if holes are filled)
        def families(i, cur):
            yield cur
            for j in range(i, len(C)):
                if all(t.far(plus[j], plus[q]) for q in cur): yield from families(j+1, cur+[j])
        for F in families(0, []):
            guard()
            S = set().union(*(C[j] for j in F)) if F else set(); hol = set().union(*(inner[j] for j in F)) if F else set()
            if any(s not in S for s in t.empty): continue                           # an empty site outside: no field u exists
            out = [s for s in vs if s not in S and s not in hol]; got = False
            for uc in itertools.product(*[t.var[s] for s in out]):
                u = {s: (d,) for s, d in zip(out, uc)}
                ou = lambda s: u.get(s, (0,))
                cells = [c for c in t.act_cells if not any(v in S or v in hol for v in c)]
                if any(max(ou(v)[0] for v in c)-min(ou(v)[0] for v in c) > 1 for c in cells): continue
                base = t.cellw(ou, cells)
                for s in out: base *= t.sitew(s, u[s])
                parts = []
                for j in F:
                    I = C[j]; ins = [s for s in vs if s in I or s in inner[j]]; reg = set().union(*t.cells_of(I)); lst = []
                    for ch in itertools.product(*[[c for k in range(len(t.var[s])+1) for c in itertools.combinations(t.var[s], k)] for s in ins]):
                        f = dict(zip(ins, ch))                                      # filling: sees f and u on I^+ only
                        def of(s):
                            if s in f: return f[s]
                            assert s in plus[j]; return () if s in t.empty else ou(s)
                        A, bad = t.atoms(of, reg)
                        if not A or not bad <= (I | inner[j]) or t.IA(A)[0] != I or not t.irr(A): continue
                        # OLD2: u_h may point to any particle inside, up to the Lipschitz bound, different labels to different particles
                        m = injections([{(s, d) for s in I | inner[j] for d in of(s) if all(t.lip(h, s, d, l, ou(l)[0]) for l in reg-I-inner[j])}
                                        for h in sorted(inner[j])])
                        w = t.cellw(of, [c for c in t.act_cells if c in t.cells_of(I)])
                        for s in ins: w *= t.sitew(s, f[s])
                        lst.append((f, w, m))
                    parts.append(lst)
                for ch in itertools.product(*parts):
                    X = dict(u); w = base; m = 1; got = True
                    for f, wf, mf in ch: X.update(f); w *= wf; m *= mf
                    key = tuple(X[s] for s in vs); mult[key] = mult.get(key, 0)+m; Z += w*m; holes += bool(hol)
            fam += got; most = max(most, len(F) if got else 0)
        return mult, Z, fam, most, holes
    def lip(t, h, s, d, l, dl):
        """|u_h - u_l| <= J |h-l| if u_h points to the particle at site s with displacement d (grid units, 6 per site)"""
        N = t.N; w = lambda a: (a+N//2) % N-N//2
        x, y = 6*w(s[0]-h[0])+d-dl, 6*w(s[1]-h[1]); return max(abs(x), abs(y), abs(x+y)) <= t.J*t.dist(h, l)

def run(name, var, empty=(), **kw):
    print('---', name, 'positions', sum(map(len, var.values())), 'fixed empty sites', len(empty), kw)
    for variant in ('NEW', 'OLD2', 'OLD1'):
        t0 = time.time(); N = kw['N']; f = lambda s: (s[0] % N, s[1] % N)
        t = Toy(var={f(s): d for s, d in var.items()}, empty=[f(s) for s in empty], variant=variant, **kw); D = t.direct(); mult, Z, fam, most, holes = t.polymer()
        hist = {}
        for X in D: hist[mult.get(X, 0)] = hist.get(mult.get(X, 0), 0)+1
        Zd = sum(D.values(), Fr(0)); good = set(hist) == {1} and set(mult) <= set(D)
        print('%-4s all X %d, families of label sets %d, most polymers %d, data with unfilled holes %d | multiplicity:number of X %s | polymer sum %s direct sum (ratio %.6f) | %s %.0fs %dMB'
              % (variant, len(D), fam, most, holes, dict(sorted(hist.items())), '==' if Z == Zd else '!=', float(Z/Zd), 'PASS' if good else 'FAILS', time.time()-t0,
                 resource.getrusage(resource.RUSAGE_SELF).ru_maxrss >> 20)); sys.stdout.flush()
        assert variant != 'NEW' or good and Z == Zd

def fcc(N=16, trials=60):
    """the filling (4.1) on the fcc lattice itself (torus N Lam in coordinates mod 2N), random unions of balls"""
    M = 2*N; rnd = random.Random(1); sites = [p for p in itertools.product(range(M), repeat=3) if sum(p) % 2 == 0]
    if N > 8: M = N; sites = [p for p in itertools.product(range(M), repeat=3) if sum(p) % 2 == 0]
    loc = [((0, 0, 0), (a, b, 0), (a, 0, c), (0, b, c)) for a, b, c in itertools.product((1, -1), repeat=3)]
    for i in range(3):
        for s in (1, -1): m = [0]*3; m[i] = s; loc.append(tuple(tuple(m[k]+(q if k == j else 0) for k in range(3)) for j in range(3) for q in (1, -1)))
    cells = lambda l: [frozenset(tuple((x+y) % M for x, y in zip(p, l)) for p in c) for c in loc]
    d2 = lambda a, b: sum(min((x-y) % M, (y-x) % M)**2 for x, y in zip(a, b)); before = after = 0
    for _ in range(trials):
        cen = [(rnd.choice(sites), rnd.choice((2, 4, 6, 9, 12))) for _ in range(rnd.randint(3, 12))]
        I0 = {l for l in sites if any(d2(l, c) <= r for c, r in cen)}
        if len(I0) == len(sites): continue
        N0 = {c for l in I0 for c in cells(l)}; inner = {l for l in sites if all(c in N0 for c in cells(l))}
        I1 = I0 | {l for l in sites if l not in I0 and all(c & I0 for c in cells(l))}; N1 = {c for l in I1 for c in cells(l)}
        before += len(inner-I0); after += len({l for l in sites if all(c in N1 for c in cells(l))}-I1)
        assert N1 == N0 and inner == I1 and all(any(not (c & I1) for c in cells(l)) for l in sites if l not in I1)
    print('fcc torus with %d labels, %d random unions of balls: interior labels of N_I outside I before filling %d, after filling %d; cells added 0' % (len(sites), trials, before, after))

fcc()
A = sys.argv[1] if len(sys.argv) > 1 else 'small'
if A == 'small':
    run('two empty sites, one hole between them', {(0, 0): (0, 1), (0, 1): (0, 1), (2, -1): (0,), (-2, 1): (0,), (7, 6): (0, 2)}, N=14, RAD=(0, 0, 1), r1=0, rs=0, J=6)
    run('three empty sites, one hole', {(0, 0): (0, 1, 2), (2, 0): (0,), (-2, 2): (0,), (0, -2): (0,), (0, 1): (0, 1)}, N=14, RAD=(0, 0, 1, 3), r1=0, rs=0, J=6)
    run('two far empty sites, heavy only together', {(0, 0): (0,), (7, 0): (0,), (3, 0): (0, 1), (0, 7): (0, 2)}, N=15, RAD=(0, 0, 4), r1=0, rs=0, J=6)
else:
    ring = [(4, 0), (0, 4), (-4, 4), (-4, 0), (0, -4)]
    run('ring of empty sites with an island', {(4, -4): (0,), (0, 0): (0, 1), (2, 2): (0, 1), (1, 0): (0, 1), (-2, -2): (0, 1)}, ring, N=16, RAD=(0, 0, 1), r1=0, rs=0, J=6)
    run('r1 = 1', {(0, 0): (0, 1), (3, 0): (0,), (-3, 3): (0,), (0, -3): (0,), (1, 1): (0, 1, 2)}, N=16, RAD=(0, 0, 1), r1=1, rs=0, J=6)
print('RESULT toy_count_2d', A, 'done')
