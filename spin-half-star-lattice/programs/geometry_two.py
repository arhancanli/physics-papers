# geometry_two.py - the finite checks of the geometry, program two. Vertices are triples (t,x,y); (0,x,y) is joined to (1,x,y), (1,x-1,y), (1,x,y-1). Faces are found as closed walks of length six.
import collections
def nb(v):
    t, x, y = v
    return [(1, x, y), (1, x - 1, y), (1, x, y - 1)] if t == 0 else [(0, x, y), (0, x + 1, y), (0, x, y + 1)]
memo = {}
def faces(v):
    if v not in memo:
        r = set()
        def go(p):
            if len(p) == 6:
                if v in nb(p[-1]): r.add(frozenset(p))
                return
            for y in nb(p[-1]):
                if y not in p: go(p + [y])
        go([v]); assert len(r) == 3; memo[v] = r
    return memo[v]
def ball(v, radius):
    D = {v: 0}; q = [v]
    for x in q:
        if D[x] < radius:
            for y in nb(x):
                if y not in D: D[y] = D[x] + 1; q.append(y)
    return D
def run(size):
    turns = (lambda w: nb(w)) if size == 19 else (lambda w: nb(w)[:1]); P = {}; C = {}
    def patch(w, n):
        if (w, n) not in P:
            F = set(faces(w))
            if size == 19:
                for p in nb(w):
                    if p != n: F |= faces(p)
            P[w, n] = frozenset(x for g in F for x in g); assert len(P[w, n]) == size
        return P[w, n]
    for u in ((0, 0, 0), (1, 0, 0)):
        for n in turns(u):
            q = patch(u, n); near = set(q) | {y for x in q for y in nb(x)}; blocked = [x for x in ball(u, 18) if any(patch(x, m) & near for m in turns(x))]
            F = {g for x in blocked for g in faces(x)}; ver = {x for g in F for x in g}; inner = {x for x in ver if faces(x) <= F}; ring = ver - inner; D = ball(u, 20)
            steps = [(a, b) for a in ring for b in nb(a) if b in ring and len([g for g in faces(a) & faces(b) if g in F]) == 1]      # edges between the disc and the outside
            seen = [steps[0][0]]
            for a in seen:
                for x, y in steps:
                    if x == a and y not in seen: seen.append(y)
            assert set(blocked) <= inner and len(steps) == 2 * len(ring) and set(seen) == ring
            C[u, n] = (ver, ring); print("patch %d: blocked %d, faces %d, boundary path %d, distances %d and %d" % (size, len(blocked), len(F), len(ring), min(D[x] for x in ring), max(D[x] for x in ver)))
    best = 0; h = collections.Counter()
    for (u, n), (ver, ring) in C.items():
        for w in ring:
            for m in turns(w):
                m0 = (m[0], m[1] - w[1], m[2] - w[2]); K = C[(w[0], 0, 0), m0][1]; c = sum((x[0], x[1] + w[1], x[2] + w[2]) not in ver for x in K); h[c] += 1; best = max(best, c)
    print("RESULT patch %d: N = %d in %d cases %s OK" % (size, best, sum(h.values()), dict(sorted(h.items()))))
run(19); run(13)
# tiles: colour the faces with three colours; a tile is a face of colour one
hexagon = lambda x, y: frozenset(((0, x, y), (1, x, y), (0, x + 1, y), (1, x + 1, y - 1), (0, x + 1, y - 1), (1, x, y - 1)))
tile = lambda m, n: hexagon(m - n, m + 2 * n)
W = {v for m in (1, 2) for n in (1, 2) for v in tile(m, n)}; inside = [g for g in {g for v in W for g in faces(v)} if g <= W]
def good(order):
    old = set()
    for g in order:
        B = old & g
        if old:
            s = [next(iter(B))]
            for x in s: s += [y for y in nb(x) if y in B and y not in s]
            if set(s) != B or any(y in g - B for x in old - B for y in nb(x)): return False
        old |= g
    return old == W
order = [hexagon(*f) for f in ((-1, 5), (0, 4), (0, 3), (0, 5), (0, 6), (1, 4))]
print("RESULT the 2 x 2 parallelogram: %d vertices, %d hexagons, the order of the paper is allowed" % (len(W), len(inside)), "OK" if set(order) == set(inside) and good(order) else "FAIL")
