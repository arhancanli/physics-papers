"""The oxygen networks of ice Ih and Ic from crystal coordinates, their finite quotients, and exact counts (used by program B and by the tests).
Ih: P6_3/mmc, positions 4f with z = 1/16 and ideal axis ratio; Ic: diamond. Bonds = pairs at the nearest-neighbour distance."""
import itertools, math
from collections import defaultdict
from fractions import Fraction as F
s3 = math.sqrt(3)

def crystal(lat):
    if lat == 'H':
        L = [(1, 0, 0), (-.5, s3/2, 0), (0, 0, math.sqrt(8/3))]; z = 1/16; d = math.sqrt(3/8)
        fr = [(1/3, 2/3, z), (2/3, 1/3, z+.5), (2/3, 1/3, -z), (1/3, 2/3, .5-z)]
    else: L = [(0, .5, .5), (.5, 0, .5), (.5, .5, 0)]; fr = [(0, 0, 0), (.25, .25, .25)]; d = s3/4
    P = [tuple(sum(f[i]*L[i][k] for i in range(3)) for k in range(3)) for f in fr]; nb = []
    for p in P:
        l = [(j, t) for j, q in enumerate(P) for t in itertools.product(range(-2, 3), repeat=3)
             if abs(math.dist([q[k]+sum(t[i]*L[i][k] for i in range(3)) for k in range(3)], p)-d) < 1e-6]
        assert len(l) == 4; nb.append(l)
    return L, P, nb

def det3(M): return sum(M[0][i]*(M[1][(i+1) % 3]*M[2][(i+2) % 3]-M[1][(i+2) % 3]*M[2][(i+1) % 3]) for i in range(3))

def classes(nb):
    """the two classes of the bipartite network"""
    c = [0]+[None]*(len(nb)-1)
    while None in c:
        for a in range(len(nb)):
            if c[a] is not None:
                for b, _ in nb[a]: assert c[b] in (None, 1-c[a]); c[b] = 1-c[a]
    return c

def quotient(nb, M):
    """multigraph of the network modulo the translations spanned by the rows of the integer matrix M"""
    D = abs(det3(M)); d = F(det3(M)); cells = {}
    inv = [[(M[(j+1) % 3][(i+1) % 3]*M[(j+2) % 3][(i+2) % 3]-M[(j+1) % 3][(i+2) % 3]*M[(j+2) % 3][(i+1) % 3])/d for j in range(3)] for i in range(3)]
    red = lambda t: tuple(sum(t[i]*inv[i][j] for i in range(3)) % 1 for j in range(3))
    for t in itertools.product(range(D), repeat=3):
        k = red(t)
        if k not in cells: cells[k] = (len(cells), t)
        if len(cells) == D: break
    m = len(nb); c = classes(nb)
    return D*m, [(i*m+a, cells[red(tuple(x+y for x, y in zip(t, u)))][0]*m+b) for i, t in cells.values() for a in range(m) if c[a] == 0 for b, u in nb[a]]

def vertex_sum(V, E, weight, loose=()):
    """sum over 0/1 variables on the bonds of the product over the vertices of weight(list of (value, end), loose values)"""
    inc = [[] for _ in range(V)]; adj = [set() for _ in range(V)]; nl = [0]*V
    for e, (x, y) in enumerate(E): inc[x].append((e, 0)); inc[y].append((e, 1)); adj[x].add(y); adj[y].add(x)
    for v in loose: nl[v] += 1
    seen = set(); st = {0: 1}
    while len(seen) < V:
        v = max((v for v in range(V) if v not in seen), key=lambda v: (len(adj[v] & seen), -v)); old = []; new = []; loops = 0
        for e, end in inc[v]:
            o = E[e][1-end]
            if o == v: loops += end == 0
            elif o in seen: old.append((e, end))
            else: new.append((e, end))
        ns = defaultdict(int); mask = sum(1 << e for e, _ in old)
        for s, c in st.items():
            ob = [((s >> e) & 1, end) for e, end in old]
            for bits in itertools.product((0, 1), repeat=len(new)+loops+nl[v]):
                w = weight(ob+[(b, e[1]) for b, e in zip(bits, new)]+[x for b in bits[len(new):len(new)+loops] for x in ((b, 0), (b, 1))], bits[len(new)+loops:])
                if w: ns[(s & ~mask) | sum(b << e for b, (e, _) in zip(bits, new))] += c*w
        st = ns; seen.add(v)
    return sum(st.values())

out = lambda b, l: sum(x if end == 0 else 1-x for x, end in b)+sum(l)              # number of arrows that leave the vertex
ice = lambda b, l: 1 if len(b)+len(l) == 4 and out(b, l) == 2 else 0
loop3 = lambda b, l: 0 if any(l) else {0: 3, 2: 1, 4: 3}.get(sum(x for x, _ in b), 0)     # 3 times the weight of the loop form
def Z(V, E, loose=()): return vertex_sum(V, E, ice, loose)
def f(V, E, loose=()): return F(vertex_sum(V, E, loop3, loose), 3**V)
