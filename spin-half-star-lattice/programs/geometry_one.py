# geometry_one.py - the finite checks of the geometry, program one. A vertex of the honeycomb lattice is the set of its three faces; a face is a point of the triangular lattice.
import itertools, collections
STEPS = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
add = lambda a, b: (a[0] + b[0], a[1] + b[1])
sub = lambda a, b: (a[0] - b[0], a[1] - b[1])
corners = lambda f: [frozenset((f, add(f, STEPS[i]), add(f, STEPS[(i + 1) % 6]))) for i in range(6)]
adjacent = lambda f: [add(f, s) for s in STEPS]
def neighbours(v):
    r = []
    for a, b in itertools.combinations(sorted(v), 2):
        c = [z for z in adjacent(a) if z in adjacent(b)]
        assert len(c) == 2
        r += [frozenset((a, b, z)) for z in c if z not in v]
    return r
vertices = lambda F: {v for f in F for v in corners(f)}
edges = lambda vs: {frozenset((v, u)) for v in vs for u in neighbours(v)}
def distances(v, radius):
    D = {v: 0}; q = collections.deque([v])
    while q:
        x = q.popleft()
        if D[x] < radius:
            for y in neighbours(x):
                if y not in D: D[y] = D[x] + 1; q.append(y)
    return D
def patch_faces(w, n, size):                                    # 13: faces at w; 19: faces at w and at its two neighbours other than n
    F = set(w)
    if size == 19:
        for p in neighbours(w):
            if p != n: F |= p
    return F
A0, B0 = frozenset(((0, 0), (1, 0), (0, 1))), frozenset(((0, 0), (1, 0), (1, -1)))      # one vertex of each type
def connected(X):
    X = set(X); s = [X.pop()]
    while s:
        for y in neighbours(s.pop()):
            if y in X: X.discard(y); s.append(y)
    return not X
def run(size):
    turns = lambda w: neighbours(w) if size == 19 else neighbours(w)[:1]
    memo = {}
    def patch(w, n):
        if (w, n) not in memo: memo[w, n] = frozenset(vertices(patch_faces(w, n, size)))
        return memo[w, n]
    disc = {}
    for u in (A0, B0):
        for n in turns(u):
            q = patch(u, n); assert len(q) == size
            near = set(q) | {y for v in q for y in neighbours(v)}
            blocked = {x for x in distances(u, 20) if any(patch(x, m) & near for m in turns(x))}        # some turn of the patch at x has a common edge with the lost patch
            F = {f for x in blocked for f in x}; ring = collections.defaultdict(list); count = 0
            for f in F:
                c = corners(f)
                for i in range(6):
                    a, b = c[i - 1], c[i]; g = [z for z in a & b if z != f][0]
                    if g not in F: ring[a].append(b); ring[b].append(a); count += 1
            path = [next(iter(ring))]; path.append(ring[path[0]][0])
            while True:
                x = [z for z in ring[path[-1]] if z != path[-2]][0]
                if x == path[0]: break
                path.append(x)
            inner = {v for v in vertices(F) if all(f in F for f in v)}; D = distances(u, 24)
            simple = len(path) == count and all(len(z) == 2 for z in ring.values())
            assert simple and blocked <= inner and q <= blocked and all(y in blocked for v in q for y in neighbours(v)), "disc"
            disc[u, n] = (F, path)
            shape = (len(blocked), len(F), len(path), min(D[x] for x in path), max(D[x] for x in vertices(F)))
            print("patch %d: %d vertices, %d edges, %d legs | blocked %d, faces of the disc %d, boundary path %d vertices (one simple path), distances from the centre: path at least %d, disc at most %d" % ((size, len(q), len(edges(q)), sum(len(e & q) == 1 for e in edges(q))) + shape))
    def placed(w, m):                                           # the disc of w with the turn m, moved from the origin
        o = A0 if any(frozenset(add(f, t) for f in A0) == w for t in w) else B0
        t = [t for t in [sub(min(w), min(o))]][0]; assert frozenset(add(f, t) for f in o) == w
        n0 = frozenset(sub(f, t) for f in m)
        if (o, n0) not in disc: n0 = next(k[1] for k in disc if k[0] == o)
        return [frozenset(add(f, t) for f in x) for x in disc[o, n0][1]]
    N = 0; hist = collections.Counter(); segments = 0
    for (u, n), (F, path) in disc.items():
        VF = vertices(F)
        for w in path:
            for m in turns(w):
                new = [x not in VF for x in placed(w, m)]; c = sum(new); hist[c] += 1; N = max(N, c)
                segments = max(segments, sum(new[i] and not new[i - 1] for i in range(len(new))))
    print("RESULT patch %d: at most N = %d new vertices, in %d cases %s, segments %d OK" % (size, N, sum(hist.values()), dict(sorted(hist.items())), segments))
run(19); run(13)
# --- tiles and the parallelogram R_{2,2}
tile = lambda m, n: (m - n, m + 2 * n)
W = vertices([tile(m, n) for m in (1, 2) for n in (1, 2)]); inside = [(x, y) for x in range(-4, 6) for y in range(-1, 11) if vertices([(x, y)]) <= W]
order = [(-1, 5), (0, 4), (0, 3), (0, 5), (0, 6), (1, 4)]; old = set(); ok = sorted(order) == sorted(inside) and len(W) == 24; sizes = []
for f in order:
    new = vertices([f])
    if old:
        B = old & new; ok &= connected(B) and not any(y in new - B for x in old - B for y in neighbours(x)); sizes.append(len(B))
    old |= new
print("RESULT the 2 x 2 parallelogram: %d vertices, hexagons %s, common vertices with the union of the previous ones %s, connected, no other edge %s" % (len(W), order, sizes, "OK" if ok and old == W else "FAIL"))
# --- every hexagon meets at most two neighbouring columns and at most two neighbouring rows
index = {v: (m, n) for m in range(-6, 7) for n in range(-6, 7) for v in corners(tile(m, n))}; ok = True
for f in ((0, 0), (1, 0), (2, 0)):
    T = {index[v] for v in corners(f)}; ok &= all(max(t[i] for t in T) - min(t[i] for t in T) <= 1 for i in (0, 1))
print("RESULT hexagons and columns", "OK" if ok else "FAIL")
# --- the closed path through one column
def position(v): return sum(f[0] + f[1] / 2 for f in v) / 3, sum(f[1] * 3 ** .5 / 2 for f in v) / 3
def contact(m, n, d):                                            # vertex of the tile (m,n) that is joined to the tile in the direction d
    r = [v for v in corners(tile(m, n)) if any(index.get(y) == (m + d[0], n + d[1]) for y in neighbours(v))]; assert len(r) == 1; return r[0]
B = {v for m in range(1, 6) for n in range(1, 5) for v in corners(tile(m, n))}; K = [contact(3, n, d) for n in range(1, 5) for d in ((0, -1), (1, -1), (1, 0), (0, 1))]
left = {v for v in B if index[v][0] < 3} | {contact(3, n, d) for n in range(1, 5) for d in ((-1, 1), (-1, 0))}; right = {v for v in B if index[v][0] > 3}
ok = len(set(K)) == 16 and left | right | set(K) == B and all((K[j] in neighbours(K[i])) == (abs(i - j) == 1) for i in range(16) for j in range(16)) and not any(y in right for x in left for y in neighbours(x)) and any(y not in B for y in neighbours(K[0])) and any(y not in B for y in neighbours(K[-1]))
print("RESULT the path through a column: simple, no chords, separates left and right", "OK" if ok else "FAIL")
