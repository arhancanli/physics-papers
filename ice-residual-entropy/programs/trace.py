"""The gates of programs A and B against the crystal: the trace of T^M over all sectors must be the exact number of ice configurations
of the finite periodic crystal L/<ker h, M s> with h(s) = 1, counted directly from the coordinates (networks.py).
usage: trace.py [wrong].  With 'wrong' the bond B2(t) - B1(t+t3) of Ih is moved by one cell in program A; the last cylinder must see it."""
import itertools, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import order_a, order_b
from networks import crystal, det3, quotient, Z

def trace(N, G, perm):
    tot = 0
    for s0 in range(1 << N):
        v = {s0: 1}
        for a, b in G:
            w = {}
            for s, c in v.items():
                for u in ((s,) if (s >> a & 1) == (s >> b & 1) else (s, s ^ (1 << a) ^ (1 << b))): w[u] = w.get(u, 0)+c
            v = w
        tot += v.get(sum(1 << perm[i] for i in range(N) if s0 >> i & 1), 0)
    return tot

def cell(lat, h, M):
    nb, B = order_b.basis(lat)
    vs = sorted((t for t in itertools.product(range(-6, 7), repeat=3) if any(t) and sum(x*y for x, y in zip(t, h)) % M == 0), key=lambda t: sum(x*x for x in t))[:60]
    for m in itertools.combinations(vs, 3):
        if abs(det3(m)) == M: return quotient(nb, [tuple(sum(x[i]*B[i][k] for i in range(3)) for k in range(3)) for x in m])

CASES = (('C', (1, 2, 4), 3), ('C', (1, 2, 4), 5), ('C', (2, 3, 7), 4), ('C', (1, 3, 6), 4), ('H', (1, 3, 1), 2), ('H', (1, 3, 1), 3), ('H', (1, 3, 2), 2), ('H', (1, 4, 1), 3), ('H', (2, 3, 1), 2), ('H', (1, 3, 1), 5))
wrong = len(sys.argv) > 1; bad = 0
if wrong:
    right = order_a.bonds_of; CASES = CASES[-1:]
    order_a.bonds_of = lambda lat, h: (right(lat, h)[0], right(lat, h)[1][:-1]+[('d', 'a', h[2]+1)])
for lat, h, M in CASES:
    a = order_a.gates(lat, h, M); b = order_b.gates(lat, h, M); r = trace(*a), trace(*b), Z(*cell(lat, h, M)); ok = len(set(r)) == 1; bad += not ok
    print('ok  ' if ok else 'FAIL', f'{lat} {h} M={M} N={a[0]},{b[0]}: trace A {r[0]}, trace B {r[1]}, direct count {r[2]}')
if wrong: print('REFUSED: the direct count sees the wrong bond' if bad else 'CONTROL NOT REFUSED'); sys.exit(1 if bad else 0)
print(f'RESULT trace: {len(CASES)} of {len(CASES)} cylinders agree' if not bad else 'FAILED'); sys.exit(int(bool(bad)))
