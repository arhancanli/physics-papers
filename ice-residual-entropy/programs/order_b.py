"""Cylinders, program B: gates from the crystal coordinates (networks.py), with its own search for an order.
usage: order_b.py LATTICE p,q,r M"""
import itertools, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from networks import crystal, det3, classes

def basis(lat):
    """the primitive translations t1, t2, t3 of the paper, read off from the neighbours of the first oxygen"""
    nb = crystal(lat)[2]; by = {}; [by.setdefault(j, []).append(t) for j, t in nb[0]]
    l = [v for v in by.values() if len(v) >= 3][0]; B = [tuple(x-y for x, y in zip(t, l[0])) for t in l[1:]]
    return nb, B if lat == 'C' else B+[(0, 0, 1)]

def coords(t, B):
    r = [F(det3([t if i == j else B[i] for i in range(3)]), det3(B)) for j in range(3)]; assert all(x.denominator == 1 for x in r); return [int(x) for x in r]

def graph(lat, h):
    nb, B = basis(lat); c = classes(nb)
    return len(nb), [(a, b, sum(x*y for x, y in zip(coords(t, B), h))) for a in range(len(nb)) if c[a] == 0 for b, t in nb[a]]

def gates(lat, h, M):
    m, E = graph(lat, h); R = max(map(abs, h))+3; best = None; U = 2 if m == 2 else 8
    cand = ((0, 2*x+1) for x in range(-2*R, 2*R)) if m == 2 else ((0, 8*x+r[0], 8*y+r[1], 8*z+r[2]) for r in itertools.permutations((3, 5, 7)) for x in range(-R, R) for y in range(-R, R) for z in range(-R, R))
    for o in cand:
        low = [0]*m; cost = 0
        for a, b, s in E: d = o[b]+U*s-o[a]; low[b if d > 0 else a] += 1; cost += abs(d)
        if all(x == 2 for x in low) and (best is None or cost < best[0]): best = (cost, o)
    if best is None: sys.exit('no order found')
    cost, o = best; assert cost % U == 0; N = cost//U; t = lambda a, n: U*n+o[a]
    span = 3*(max(abs(x) for x in o)//U+max(map(abs, h))+3)
    pend = [(k, n) for k, (a, b, s) in enumerate(E) for n in range(-span, span) if min(t(a, n), t(b, n+s)) < 0 <= max(t(a, n), t(b, n+s))]
    assert len(pend) == N; slot = {e: i for i, e in enumerate(pend)}; G = []
    ev = sorted((t(a, n), a, n) for a in range(m) for n in range(-span, span+M) if 0 <= t(a, n) < U*M); assert len(ev) == m*M
    for tm, v, n in ev:
        inc = [((k, n), t(b, n+s)) for k, (a, b, s) in enumerate(E) if a == v]+[((k, n-s), t(a, n-s)) for k, (a, b, s) in enumerate(E) if b == v]
        lo = [e for e, x in inc if x < tm]; up = [e for e, x in inc if x > tm]; assert len(lo) == len(up) == 2
        a, b = slot.pop(lo[0]), slot.pop(lo[1]); slot[up[0]] = a; slot[up[1]] = b; G.append((a, b))
    return N, G, [slot[(k, n+M)] for k, n in pend]

if __name__ == '__main__':
    N, G, p = gates(sys.argv[1], tuple(map(int, sys.argv[2].split(','))), int(sys.argv[3])); print(N, len(G)); print(*[f'{a} {b}' for a, b in G]); print(*p)
