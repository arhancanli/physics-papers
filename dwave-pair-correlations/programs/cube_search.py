"""Program A for Lemma 3.3 (cube).   python cube_search.py [chain]
Sites carry the letters 0,t,s,2 (coded 0,1,2,3).  A hop of colour P moves 0->t->2 at one end of an edge and 2->t->0 at the other,
a hop of colour Q does the same with s.  Breadth-first search over all configurations of the 2x2x2 cube; integers only.
Claim: the classes are the values of (charge, parity of the number of s), plus two single frozen configurations.
With the word chain the same test is made for a chain of four sites; it must be refused."""
import collections, itertools, sys
UP = ({0: 1, 1: 3}, {0: 2, 2: 3}); DOWN = ({1: 0, 3: 1}, {2: 0, 3: 2})
def neighbours(a, edges):
    for x, y in edges:
        for u, v in ((x, y), (y, x)):
            for c in (0, 1):
                if a[u] in UP[c] and a[v] in DOWN[c]:
                    b = list(a); b[u] = UP[c][a[u]]; b[v] = DOWN[c][a[v]]; yield tuple(b)
def frozen(a, edges): return all({a[x], a[y]} == {1, 2} for x, y in edges)
if "chain" in sys.argv: sites, name = [(i, 0, 0) for i in range(4)], "chain of 4"
else: sites, name = list(itertools.product((0, 1), repeat=3)), "cube 2x2x2"
edges = [(i, j) for i, p in enumerate(sites) for j, q in enumerate(sites) if i < j and sum(abs(a - b) for a, b in zip(p, q)) == 1]
seen, classes = set(), []
for a in itertools.product(range(4), repeat=len(sites)):
    if a in seen: continue
    queue, size, key, isfrozen = collections.deque([a]), 0, (sum((-1, 0, 0, 1)[z] for z in a), a.count(2) % 2), frozen(a, edges); seen.add(a)
    while queue:
        u = queue.popleft(); size += 1
        for w in neighbours(u, edges):
            assert (sum((-1, 0, 0, 1)[z] for z in w), w.count(2) % 2) == key      # charge and parity are conserved
            if w not in seen: seen.add(w); queue.append(w)
    classes.append((key, size, isfrozen))
free = [k for k, n, f in classes if not f]; fr = [n for k, n, f in classes if f]
print("%s: %d configurations, %d edges, %d classes, %d values of (charge, parity), frozen configurations %d, each a class of its own: %s" % (name, 4 ** len(sites), len(edges), len(classes), len({k for k, _, _ in classes}), len(fr), all(n == 1 for n in fr)))
ok = len(free) == len(set(free)) and len(fr) == 2 and all(n == 1 for n in fr)
if not ok: print("REFUSED: configurations that are not frozen and have equal charge and parity form more than one class"); sys.exit(1)
print("RESULT cube_search OK")
