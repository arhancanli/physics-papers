"""Cylinders, program A: an order of the oxygens of the cylinder L/ker(p,q,r), written as a list of gates.
usage: order_a.py LATTICE p,q,r M.  Output: N and the number of gates; the gates; the slot of every pending bond after M cells.
Oxygen (type, n) stands for the class of the cells t with p t1 + q t2 + r t3 = n. The program looks for times on a grid of 1/16
such that every oxygen has two earlier and two later neighbours, and asserts it for every oxygen it uses."""
import itertools, sys

def bonds_of(lat, h):
    if lat == 'C': return 'AB', [('A', 'B', 0)]+[('A', 'B', x) for x in h]
    p, q, r = h                                     # b = A1, a = B1, c = A2, d = B2 of the paper
    return 'abcd', [('b', 'a', 0), ('b', 'a', p), ('b', 'a', q), ('b', 'c', 0), ('c', 'd', 0), ('c', 'd', p), ('c', 'd', q), ('d', 'a', r)]

def times(types, bonds, h):
    m = len(types); best = None; rng = max(abs(x) for x in h)+1; res = [2*i+1 for i in range(m)]
    span = range(-rng, rng+1) if m == 2 else range(-min(rng, 17), min(rng, 17)+1)
    for off in itertools.product(span, repeat=m-1):
        t = {types[0]: res[0]}; t.update({types[i+1]: 16*off[i]+res[i+1] for i in range(m-1)}); early = dict.fromkeys(types, 0); cost = 0
        for a, b, s in bonds:
            d = t[b]+16*s-t[a]; early[a] += d < 0; early[b] += d > 0; cost += abs(d)
        if all(v == 2 for v in early.values()) and cost % 16 == 0 and (best is None or cost < best[0]): best = (cost, t)
    if best is None: sys.exit('no order found')
    return best[0]//16, best[1]

def gates(lat, h, M):
    types, bonds = bonds_of(lat, h); N, t = times(types, bonds, h); time = lambda ty, n: 16*n+t[ty]
    ends = lambda e: (time(bonds[e[0]][0], e[1]), time(bonds[e[0]][1], e[1]+bonds[e[0]][2]))
    def at(ty, n):
        for k, (a, b, s) in enumerate(bonds):
            if a == ty: yield (k, n), time(b, n+s)
            if b == ty: yield (k, n-s), time(a, n-s)
    R = 3*(max(abs(x) for x in h)+1)+M+5
    pend = sorted((k, n) for k in range(len(bonds)) for n in range(-R, R) if min(ends((k, n))) < 0 <= max(ends((k, n))))
    assert len(pend) == N; bit = {e: i for i, e in enumerate(pend)}; G = []
    for tm, ty, n in sorted((time(ty, n), ty, n) for ty in types for n in range(-R, R)):
        if 0 <= tm < 16*M:
            E = list(at(ty, n)); low = [e for e, o in E if o < tm]; up = [e for e, o in E if o > tm]; assert len(low) == len(up) == 2
            a, b = bit.pop(low[0]), bit.pop(low[1]); bit[up[1]] = a; bit[up[0]] = b; G.append((a, b))
    return N, G, [bit[(k, n+M)] for k, n in pend]

if __name__ == '__main__':
    N, G, perm = gates(sys.argv[1], tuple(map(int, sys.argv[2].split(','))), int(sys.argv[3]))
    print(N, len(G)); print(*[f'{a} {b}' for a, b in G]); print(*perm)
