"""Small tests of the combinatorial lemmas of the paper (section numbers as in the paper). Exact integer arithmetic
except where 'simulation' is printed. Python 3.9+, no packages. A test can refute a lemma, it cannot prove one."""
import itertools, math, random, sys
random.seed(20261224)
E = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
DIR = E + [(-a, -b, -c) for a, b, c in E]
add = lambda p, d: (p[0] + d[0], p[1] + d[1], p[2] + d[2])
sub = lambda p, d: (p[0] - d[0], p[1] - d[1], p[2] - d[2])
bad = 0
def report(name, ok, extra=""):
    global bad
    bad += 0 if ok else 1
    print(("ok      " if ok else "FAILED  ") + name + (": " + extra if extra else ""))

def shadow(S):
    return sum(len({p[:i] + p[i + 1:] for p in S}) for i in range(3))
def sphere(r):
    return [p for p in itertools.product(range(-r, r + 1), repeat=3) if max(map(abs, p)) == r]
def graph(V):
    ix = {v: i for i, v in enumerate(V)}; e = []
    for v in V:
        for d in E:
            u = add(v, d)
            if u in ix: e.append((ix[v], ix[u]))
    return len(ix), e
def connected_without_bridge(n, edges, skip):
    """(connected?, has a bridge?) of the graph with edge number skip removed; iterative depth-first search"""
    adj = [[] for _ in range(n)]
    for k, (a, b) in enumerate(edges):
        if k != skip: adj[a].append((b, k)); adj[b].append((a, k))
    num = [-1] * n; low = [0] * n; num[0] = 0; c = 1; bridge = False; st = [(0, -1, iter(adj[0]))]
    while st:
        v, pe, it = st[-1]
        for u, k in it:
            if k == pe: continue
            if num[u] < 0:
                num[u] = low[u] = c; c += 1; st.append((u, k, iter(adj[u]))); break
            low[v] = min(low[v], num[u])
        else:
            st.pop()
            if st:
                w = st[-1][0]; low[w] = min(low[w], low[v]); bridge |= low[v] > num[w]
    return c == n, bridge
# 1. Lemma "spheres": S(r) is 3-edge-connected
for r in (1, 2, 3, 4):
    n, e = graph(sphere(r)); ok = n == 24 * r * r + 2
    for k in range(len(e)):
        con, br = connected_without_bridge(n, e, k); ok &= con and not br
    report(f"S({r}) stays connected after removal of any two bonds", ok, f"{n} sites, {len(e)} bonds")
# 2. isolated vacancies
def isolated(sites, tries):
    V = set(); s = list(sites)
    for _ in range(tries):
        v = random.choice(s)
        if not any(add(v, d) in V for d in itertools.product((-1, 0, 1), repeat=3)): V.add(v)
    return V
ok = True
for r in (1, 2, 3):
    for _ in range(40):
        V = isolated(sphere(r), 300); n, e = graph([p for p in sphere(r) if p not in V]); ok &= connected_without_bridge(n, e, -1)[0]
report("S(r) minus isolated vacancies is connected", ok, "r = 1, 2, 3, 40 random sets each")
worst, low = 0.0, 9.0
for trial in range(1500):
    n = random.choice((3, 4, 5)); V = isolated(itertools.product(range(-2, n + 2), repeat=3), random.choice((0, 40, 400, 3000)))
    m = random.choice((.1, .3, .5, .7, .9, 1)); S = {p for p in itertools.product(range(n), repeat=3) if p not in V and random.random() < m}
    if not S: continue
    con = sum(add(p, d) not in S and add(p, d) not in V for p in S for d in DIR)
    T = S | {v for v in V if sum(add(v, d) in S for d in DIR) >= 4}
    worst = max(worst, sum(add(p, d) not in T for p in T for d in DIR) / con); low = min(low, con / shadow(S))
report("vacancies: boundary(S') <= 2 contacts(S)", worst <= 2, f"largest ratio {worst:.3f}")
report("vacancies: contacts(S) >= shadow(S)", low >= 1, f"smallest ratio {low:.3f}")
low = 9.0
for trial in range(1500):
    n = random.choice((2, 3, 4, 5)); S = {p for p in itertools.product(range(n), repeat=3) if random.random() < random.choice((.2, .5, .8, 1))}
    if S: low = min(low, sum(add(p, d) not in S for p in S for d in DIR) / shadow(S))
report("no vacancies: boundary(S) >= 2 shadow(S)", low >= 2, f"smallest ratio {low:.3f}")
# 3. staircase chains and packings by them
ok = True
for _ in range(300):
    N = random.randrange(2, 80); p = (0, 0, 0); c = [p]
    for _ in range(N - 1): p = add(p, random.choice(E)); c.append(p)
    s = set(c); ok &= shadow(s) == 2 * N + 1 and sum(add(p, d) not in s for p in s for d in DIR) == 4 * N + 2
report("staircase chains: shadow 2N+1 and 4N+2 outer bonds", ok, "300 random chains")
class Staircases:
    """layer k = {x1+x2+x3=k}; every hexagon of a third of the hexagons between two layers is turned by a fair coin"""
    def __init__(self, seed): self.seed = seed; self.c = {}
    def coin(self, key, n):
        if key not in self.c: self.c[key] = random.Random(repr((self.seed, key))).randrange(n)
        return self.c[key]
    def step(self, x):
        d = (x[0] - x[1] - self.coin(sum(x), 3)) % 3         # x = w + e_1, w + e_2, w + e_3 for d = 1, 2, 0
        i = {1: 0, 2: 1, 0: 2}[d]; w = sub(x, E[i])
        return add(x, E[(i + 1) % 3 if self.coin(w, 2) else (i + 2) % 3])
    def back(self, y): return [x for x in (sub(y, d) for d in E) if self.step(x) == y]
ok = True; cnt = [0, 0, 0]
for seed in range(30):
    P = Staircases(seed)
    for y in itertools.product(range(-4, 5), repeat=3): ok &= len(P.back(y)) == 1
    for x in itertools.product(range(-4, 5), repeat=3): cnt[E.index(sub(P.step(x), x))] += 1
report("staircase packings: every site has exactly one predecessor", ok, "30 packings; frequencies of the three steps " + " ".join(f"{c/sum(cnt):.3f}" for c in cnt))
# 4. simulation: decay of the number of finite clusters, packing by staircase chains
def decay(N, R, runs, seed):
    P = Staircases(seed); name = {}; box = list(itertools.product(range(-R - 1, R + 2), repeat=3))
    def chain(x):                                               # chains = pieces of N sites, cut where the layer number is 0 mod N
        k = sum(x) % N
        for _ in range(k): x = P.back(x)[0]
        return x
    for x in box: name[x] = chain(x)
    inner = lambda x: max(map(abs, x)) < R
    inf = {name[x] for x in box if not inner(x)}; fin = sorted({name[x] for x in box} - inf); ix = {c: i + 1 for i, c in enumerate(fin)}
    ed = [(ix.get(name[x], 0), ix.get(name[add(x, d)], 0)) for x in box for d in E if add(x, d) in name and name[x] != name[add(x, d)]]
    ed = [e for e in ed if e != (0, 0)]; s = 2 * N + 1; ts = [.5 / s, 1 / s, 2 / s, 3 / s]; res = [0] * 4
    for r in range(runs):
        T = sorted((random.expovariate(1), e) for e in ed); par = list(range(len(fin) + 1)); n = len(fin); k = 0
        def f(a):
            while par[a] != a: par[a] = par[par[a]]; a = par[a]
            return a
        for q, t in enumerate(ts):
            while k < len(T) and T[k][0] < t:
                a, b = f(T[k][1][0]), f(T[k][1][1]); k += 1
                if a != b: n -= 1; par[max(a, b)] = min(a, b)
            res[q] += n / runs
    rows = [(r / len(fin), math.exp(-s * t)) for r, t in zip(res, ts)]
    report(f"simulation: E n(u) <= n(0) exp(-s u), N={N}, box radius {R}, {len(fin)} finite chains", all(a <= b for a, b in rows), " ".join(f"{a:.4f}<={b:.4f}" for a, b in rows))
decay(4, 7, 60, 1); decay(8, 9, 60, 2)
# 5. exact small systems: percolation bound <= magnetisation <= sum over self-avoiding paths
def exact(shape, chi, seed):
    rnd = random.Random(seed); sites = list(itertools.product(*map(range, shape)))
    while True:                                                 # random partition into chains of two sites
        free = set(sites); name = {}; k = 0
        while free:
            x = min(free, key=lambda p: (sum(add(p, d) in free for d in DIR), rnd.random())); nb = [add(x, d) for d in DIR if add(x, d) in free]
            if not nb: break
            y = rnd.choice(nb); k += 1; name[x] = name[y] = k; free -= {x, y}
        if not free: break
    w = {}
    for x in sites:
        for d in DIR:
            y = add(x, d); a, b = name[x], name.get(y, 0)
            if a != b: w[min(a, b), max(a, b)] = w.get((min(a, b), max(a, b)), 0) + (1 if b == 0 else .5)
    K = {e: chi * m / 2 for e, m in w.items()}; Z = 0; M = [0] * (k + 1)
    for s in itertools.product((1, -1), repeat=k):
        s = (1,) + s; W = math.exp(sum(K[a, b] * s[a] * s[b] for a, b in K)); Z += W
        for i in range(k + 1): M[i] += W * s[i]
    st = {tuple(range(k + 1)): 1.0}                             # distribution of the partition into open clusters
    for (a, b), m in w.items():
        p = 1 - math.exp(-chi * m / 2); new = {}
        for q, pr in st.items():
            new[q] = new.get(q, 0) + pr * (1 - p); lo, hi = sorted((q[a], q[b])); q2 = tuple(lo if c == hi else c for c in q); new[q2] = new.get(q2, 0) + pr * p
        st = new
    th = [sum(pr for q, pr in st.items() if q[i] == q[0]) for i in range(k + 1)]
    adj = {i: [] for i in range(k + 1)}
    for (a, b), J in K.items(): adj[a].append((b, math.tanh(J))); adj[b].append((a, math.tanh(J)))
    def paths(v, seen): return 1.0 if v == 0 else sum(t * paths(u, seen | {u}) for u, t in adj[v] if u not in seen)
    return [(th[i], M[i] / Z, paths(i, {i})) for i in range(1, k + 1)]
rows = [r for j, chi in enumerate((.02, .05, .1, .2, .5)) for sh in ((2, 2, 3), (2, 2, 4), (1, 3, 4)) for r in exact(sh, chi, 7 * j + 1)]
report("exact enumeration: percolation <= magnetisation <= path sum", all(a <= b + 1e-12 and b <= c + 1e-12 for a, b, c in rows),
       f"{len(rows)} chains; smallest gaps {min(b-a for a,b,c in rows):.2e}, {min(c-b for a,b,c in rows):.2e}")
print("RESULT", "ALL TESTS PASSED" if not bad else f"{bad} TESTS FAILED"); sys.exit(1 if bad else 0)
