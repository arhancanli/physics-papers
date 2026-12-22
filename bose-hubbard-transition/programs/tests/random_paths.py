# Test (not part of the proof): random trajectories of the path expansion on small tori.  Every combinatorial statement of the
# insulator proof is checked on each trajectory: clusters, charge, removal, factorisation of the weight, two forests,
# spanning trees, both assignments of the site factors, the inequality between the weight and the two trees, and the exchange
# of two copies.   usage: random_paths.py [control]     (control: only one forest is used; the inequality must then fail)
import itertools, math, random, sys
random.seed(11); T = 1.0
class Torus:
    def __init__(s, L, d):
        s.sites = list(itertools.product(range(L), repeat=d)); s.L = L; s.d = d
        s.nb = {x: [tuple((x[i]+(e if i == j else 0)) % L for i in range(d)) for j in range(d) for e in (1, -1)] for x in s.sites}
    def dist(s, x, y): return sum(min(abs(a-b), s.L-abs(a-b)) for a, b in zip(x, y))
class Union(dict):
    def find(s, x):
        s.setdefault(x, x)
        while s[x] != x: x = s[x]
        return x
    def join(s, a, b): a, b = s.find(a), s.find(b); r = a != b; s[a] = b; return r

def go_to(tor, n, target, ev):                       # greedy return to a prescribed configuration
    while n != target:
        a = random.choice([x for x in tor.sites if n[x] > target[x]]); z = random.choice([x for x in tor.sites if n[x] < target[x]])
        b = min(tor.nb[a], key=lambda x: (tor.dist(x, z), random.random())); n[a] -= 1; n[b] += 1; ev.append((a, b))
def walk(tor, n, m, k, ev):
    for _ in range(m):
        hot = [x for x in tor.sites if n[x] > k]
        a = random.choice(hot) if hot and random.random() < .5 else random.choice([x for x in tor.sites if n[x] > 0]); b = random.choice(tor.nb[a])
        if hot and random.random() < .5: b = random.choice(hot); a = random.choice(tor.nb[b])
        if n[a] == 0: continue
        n[a] -= 1; n[b] += 1; ev.append((a, b))
def timed(ev): return [(t, a, b) for t, (a, b) in zip(sorted(random.random()*T for _ in ev), ev)]

def read(tor, copies, starts, k):
    """copies: list of event lists (t,a,b); joint gaps, values at the hops, final configurations"""
    n = [dict(s) for s in starts]; ev = sorted((t, c, a, b) for c, e in enumerate(copies) for t, a, b in e)
    rest = tuple(k for _ in copies); val = {}
    seg = {x: [(0.0, ('i', x), tuple(m[x] for m in n))] for x in tor.sites}
    for t, c, a, b in ev:
        h = (t, c, a, b)
        if n[c][a] == 0: return None
        val[h] = (n[c][a], n[c][b]); n[c][a] -= 1; n[c][b] += 1
        for x in (a, b): seg[x].append((t, h, tuple(m[x] for m in n)))
    gaps = []
    for x in tor.sites:
        q = seg[x] + [(T, ('f', x), None)]
        gaps += [(u[1], v[1], u[2], v[0]-u[0], x) for u, v in zip(q, q[1:]) if u[2] != rest]
    return n, ev, val, gaps
def logw(r, U, k):
    _, ev, val, gaps = r
    return sum(.5*math.log(val[h][0])+.5*math.log(val[h][1]+1) for h in ev) - sum(U/2*sum((m-k)**2 for m in g[2])*g[3] for g in gaps)

def factor(h, x, m, k, val, rule):
    """part of the site factor sqrt(n^>/lam) of hop h at site x that is given to the gap with m bosons"""
    a = h[2]; before = val[h][0] if x == a else val[h][1]; after = before-1 if x == a else before+1
    lo, hi = min(before, after), max(before, after); l = hi-k
    if rule == 'simple':
        amp = math.sqrt(hi/(k+1.0))
        if lo == k or hi == k: return amp
        if l < 1: return amp if m == lo else 1.0
        if l <= 3: return amp if m == hi else 1.0
        return math.sqrt(amp)
    amp = math.sqrt(hi/.87)                          # second rule, k = 1
    if lo == 1 or hi == 1: return amp
    if hi in (3, 4): share = 1.177 if hi == 3 else 1.3817; return share if m == lo else amp/share
    return math.sqrt(amp)
def bound(l, rule, m):
    if rule == 'simple': l = abs(l); return {1: 1.0, 2: 1.5, 3: 2.0}.get(l, math.sqrt((l+2)/2))
    a = {0: 1/math.sqrt(.87), 2: max(math.sqrt(2/.87), 1.177), 3: max(math.sqrt(3/.87)/1.177, 1.3817), 4: max(2/math.sqrt(.87)/1.3817, (5/.87)**.25)}
    return a[m]**2 if m <= 4 else math.sqrt((m+1)/.87)

def one_copy(tor, k, sign, control, stat):
    U = random.choice((2.0, 7.0, 20.0)); st = {x: k for x in tor.sites}; mark = tor.sites[0]; s1 = dict(st); s1[mark] += sign
    ev = []; n = dict(s1); walk(tor, n, random.randint(0, 14), k, ev); go_to(tor, n, s1, ev); r = read(tor, [timed(ev)], [s1], k); assert r and r[0][0] == s1
    n, ev, val, gaps = r; uf = Union()
    for g in gaps: uf.join(g[0], g[1])
    root = uf.find(('i', mark)); assert root == uf.find(('f', mark))                     # the marked cluster reaches time T
    comp = {}
    for h in ev: comp.setdefault(uf.find(h), []).append(h)
    ex = lambda hs: [(t, a, b) for t, c, a, b in hs]
    r0 = read(tor, [ex(comp.get(root, []))], [s1], k); assert r0 and r0[0][0] == s1; s = logw(r0, U, k)
    for t in [random.random() for _ in range(5)]:                                         # charge of the marked cluster
        c = 0
        for u, v, m, dur, x in r0[3]:
            t0 = 0.0 if u[0] == 'i' else u[0]
            if t0 < t < t0+dur: c += m[0]-k
        assert c == sign
    for c, hs in comp.items():
        if c != root: q = read(tor, [ex(hs)], [st], k); assert q and q[0][0] == st; s += logw(q, U, k)
    q = read(tor, [ex([h for h in ev if uf.find(h) != root])], [st], k); assert q and q[0][0] == st     # the rest is a trajectory
    assert abs(s-logw(r, U, k)) < 1e-8                                                    # factorisation
    _, ev, val, gaps = r0; m = len(ev); assert sum(g[3] for g in gaps) >= T-1e-12
    fw = {}
    for i, g in enumerate(gaps): fw.setdefault(g[0], []).append(i)
    assert max(map(len, fw.values())) <= 2                                                # at most two gaps forward in time
    col = {i: c for v in fw.values() for c, i in enumerate(v)}; trees = []
    for c in (0, 1):
        u = Union(); t = [i for i in col if col[i] == c]; assert all([u.join(*gaps[i][:2]) for i in t])     # a forest
        t += [i for i in col if col[i] != c and u.join(*gaps[i][:2])]; assert len(t) == m+1; trees.append(set(t))
    assert trees[0] | trees[1] == set(col)
    for rule, lam in [('simple', k+1.0)] + ([('second', .87)] if k == 1 else []):
        end = lambda h, x, mm: 1.0 if h[0] in ('i', 'f') else factor(h, x, mm, k, val, rule)
        A = [end(u, x, mm[0])*end(v, x, mm[0]) for u, v, mm, dur, x in gaps]
        for a, (u, v, mm, dur, x) in zip(A, gaps): assert a <= bound(mm[0]-k, rule, mm[0])*(1+1e-12)
        lf = [math.log(a)-U/2*(g[2][0]-k)**2*g[3] for a, g in zip(A, gaps)]
        assert abs(sum(lf)+m*math.log(lam)-logw(r0, U, k)) < 1e-8                         # weight = lam^hops * product over gaps
        P = [sum((1 if i in trees[1-c] else 2)*lf[i] for i in trees[c]) for c in (0, 1)]
        if control: P[1] = P[0] = sum(2*lf[i] for i in trees[0])
        if sum(lf) > max(P)+1e-9: stat['bad'] += 1
        M = max(P); assert control or sum(lf) <= M+math.log(.5*sum(math.exp(p-M) for p in P))+1e-9
    stat['hops'] = max(stat['hops'], m); stat['level'] = max([stat['level']]+[g[2][0] for g in gaps]); stat['one'] += 1

def two_copies(tor, k, stat):
    U = 5.0; st = {x: k for x in tor.sites}; ends = []
    for _ in range(2): n = dict(st); walk(tor, n, random.randint(1, 3), k, []); ends.append(n)
    cop = []
    for n0 in ends:
        ev = []; n = dict(n0); go_to(tor, n, st, ev); walk(tor, n, random.randint(0, 3), k, ev); go_to(tor, n, st, ev); go_to(tor, n, n0, ev); cop.append(timed(ev))
    r = read(tor, cop, ends, k); assert r and r[0] == ends; n, ev, val, gaps = r; uf = Union()
    for g in gaps: uf.join(g[0], g[1])
    marks = [v for g in gaps for v in g[:2] if v[0] in ('i', 'f')]; early = {uf.find(v) for v in marks if v[0] == 'i'}; late = {uf.find(v) for v in marks if v[0] == 'f'}
    if early & late: stat['joined'] += 1; return
    new = [[], []]
    for h in ev: t, c, a, b = h; new[1-c if uf.find(h) in late else c].append((t, a, b))
    q = read(tor, new, ends, k); assert q and q[0] == [ends[1], ends[0]] and abs(logw(q, U, k)-logw(r, U, k)) < 1e-8   # exchanged ends, same weight
    assert len(q[3]) == len(gaps)                                                          # same joint gaps
    stat['swapped'] += 1

if __name__ == '__main__':
    control = 'control' in sys.argv[1:]; stat = dict(one=0, hops=0, level=0, bad=0, joined=0, swapped=0)
    for tor, k in ((Torus(4, 2), 1), (Torus(3, 3), 1), (Torus(3, 2), 2), (Torus(6, 1), 3)):
        for i in range(1000): one_copy(tor, k, 1 if i % 2 else -1, control, stat)
        if not control:
            for i in range(1000): two_copies(tor, k, stat)
    if control: print('one tree instead of two: inequality violated', stat['bad'], 'times'); print('REFUSED' if stat['bad'] else 'CONTROL ACCEPTED'); sys.exit(1 if stat['bad'] else 0)
    print('trajectories with a mark', stat['one'], ' largest cluster', stat['hops'], 'hops, highest occupation', stat['level'])
    print('pairs of trajectories: exchanged', stat['swapped'], ' with a joining cluster', stat['joined'])
    print('RESULT random_paths all assertions hold')
