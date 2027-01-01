"""The rules of rules.py against the electrons themselves: on clusters of 4, 6 and 8 rungs every pairing state is written out
in the electron basis (anticommuting electrons, no double occupancy) and H is applied to it.  Exact integers.  Controls must fail."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import itertools, random
from rules import *
def vector(s, L, sub, holes, gauge=True):
    X, Y, p = s; n = len(L); ix = {a: i for i, a in enumerate(L)}; pairs = [(a, p.get(a, a)) for a in L if a != X]; v = {}
    g = (-1)**(ix[X]+sub[X]) if gauge else 1
    if holes == 2 and gauge: g *= (-1)**(ix[Y]+sub[Y])
    for bits in itertools.product((1, 2), repeat=len(pairs)):
        c = [0]*(2*n); sg = g
        for (a, b), u in zip(pairs, bits):
            c[ix[a]] = u; c[n+ix[b]] = 3-u
            if u == 2: sg = -sg
        if holes == 1: c[n+ix[Y]] = 1
        v[tuple(c)] = sg
    return v
def add(v, w, k):
    for c, x in w.items():
        v[c] = v.get(c, 0)+k*x
def H(v, L, bonds, t, J):            # returns 4 (H - E0), E0 = -J * rungs
    n = len(L); ix = {a: i for i, a in enumerate(L)}; r = {}
    for c, x in v.items():
        for a, b in bonds:
            for i, j in ((ix[a], ix[b]), (ix[b], ix[a])):
                for o in (0, n):
                    if c[o+i] == 0 and c[o+j]:
                        lo, hi = sorted((o+i, o+j)); k = sum(1 for m in range(lo+1, hi) if c[m]); d = list(c); d[o+i], d[o+j] = c[o+j], 0
                        d = tuple(d); r[d] = r.get(d, 0)-4*t*(-1)**k*x
        diag = 4*J*n
        for i in range(n):
            a, b = c[i], c[n+i]
            if a and b:
                if a != b:
                    diag -= 2*J; d = list(c); d[i], d[n+i] = b, a; d = tuple(d); r[d] = r.get(d, 0)+2*J*x
        r[c] = r.get(c, 0)+diag*x
    return r
def test(L, bonds, holes, steps, rnd, rate=2, gauge=True):
    nb = {a: [] for a in L}
    for a, b in bonds: nb[a].append(b); nb[b].append(a)
    sub = {a: sum(a) % 2 for a in L}; t, J = 3, 7; s = (L[0], L[0], {}); bad = 0; seen = set()
    for _ in range(steps):
        nxt = [hop1(s, y) for y in nb[s[0]]]+([hop2(s, z) for z in nb[s[1]]] if holes == 2 else []); rep = [repair(s, x, holes) for x in repairable(s, holes)]
        r = H(vector(s, L, sub, holes, gauge), L, bonds, t, J)
        for u in nxt: add(r, vector(u, L, sub, holes, gauge), 4*t)
        for u in rep: add(r, vector(u, L, sub, holes, gauge), rate*J)
        add(r, vector(s, L, sub, holes, gauge), -4*J*cost(s)); bad += any(r.values())
        n = len(L); w = vector(s, L, sub, holes); bad += len({x*(-1)**sum(1 for m in c[n:] if m == 2) for c, x in w.items()}) != 1     # one sign after the turn of layer 2
        seen.add((s[0], s[1], tuple(sorted(s[2].items())))); s = rnd.choice(nxt+rep+nxt)
    return bad, len(seen)
if __name__ == '__main__':
    rnd = random.Random(5); ok = True
    for name, a, b, per in (('ring of 4 rungs', 2, 2, False), ('2 x 3 layer', 2, 3, False), ('2 x 4 layer', 2, 4, False), ('2 x 4 layer, periodic in the long direction', 2, 4, True)):
        L = [(i, j) for i in range(a) for j in range(b)]; B = [((i, j), (i+1, j)) for i in range(a-1) for j in range(b)]+[((i, j), (i, j+1)) for i in range(a) for j in range(b-1)]+([((i, b-1), (i, 0)) for i in range(a)] if per else [])
        for holes in (1, 2):
            bad, k = test(L, B, holes, 150, rnd); print(f'{name}, {holes} hole(s): {k} different states, violations {bad}'); ok &= bad == 0
    L = [(i, j) for i in range(2) for j in range(3)]; B = [((0, j), (1, j)) for j in range(3)]+[((i, j), (i, j+1)) for i in range(2) for j in range(2)]
    c1 = test(L, B, 2, 60, rnd, rate=4)[0]; L = [(i, j) for i in range(2) for j in range(4)]; B = [((0, j), (1, j)) for j in range(4)]+[((i, j), (i, j+1)) for i in range(2) for j in range(3)]
    c2 = test(L, B, 2, 60, rnd, gauge=False)[0]
    print('control, repair J instead of J/2: violations', c1, '| control, no sign gauge: violations', c2); ok &= c1 > 0 and c2 > 0
    print('RULES', 'CONFIRMED' if ok else 'NOT CONFIRMED'); sys.exit(not ok)
