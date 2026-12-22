"""Cylinders, program C: its own search for the times (integers in units of 1/8 cell) by a median iteration from random starts.
usage: order_c.py LATTICE p,q,r M"""
import random, sys

def network(lat, h):
    p, q, r = h
    if lat == 'C': return ['A', 'B'], [('A', 'B', 0), ('A', 'B', p), ('A', 'B', q), ('A', 'B', r)]
    return ['B1', 'A1', 'A2', 'B2'], [('A1', 'B1', 0), ('A1', 'B1', p), ('A1', 'B1', q), ('A1', 'A2', 0), ('A2', 'B2', 0), ('A2', 'B2', p), ('A2', 'B2', q), ('B2', 'B1', r)]

def heights(lat, h):
    S, E = network(lat, h); K = 8; adj = {s: [] for s in S}; best = None; rnd = random.Random(1)
    for s, t, d in E: adj[s].append((t, d)); adj[t].append((s, -d))
    for _ in range(60):
        o = {s: rnd.randrange(-K*2, K*max(abs(x) for x in h)+K) for s in S}; o[S[0]] = 0
        for _ in range(60):
            moved = False
            for s in S:
                v = sorted(o[t]+K*d for t, d in adj[s]); lo, hi = v[1], v[2]
                if not lo < o[s] < hi: o[s] = max((lo+hi)//2, lo+1) if hi-lo >= 2 else rnd.randint(lo-1, hi+1); moved = True
            if not moved: break
        if moved or any(sum(o[t]+K*d < o[s] for t, d in adj[s]) != 2 or sum(o[t]+K*d > o[s] for t, d in adj[s]) != 2 for s in S): continue
        N = sum(abs(o[t]+K*d-o[s]) for s, t, d in E); assert N % K == 0
        if best is None or N//K < best[0]: best = (N//K, dict(o))
    if best is None: sys.exit('no order found')
    return best

def gates(lat, h, M):
    N, o = heights(lat, h); S, E = network(lat, h); K = 8; t = {s: o[s] % K for s in S}; steps = []; pend = []
    for s in sorted(S, key=lambda s: (t[s], S.index(s))):
        ins = []; outs = []
        for k, (a, b, d) in enumerate(E):
            for me, tm, tt in ((a, o[a], o[b]+K*d), (b, o[b]+K*d, o[a])):
                if me == s: (ins if tt < tm else outs).append((k, -((tm-t[s])//K)))
        assert len(ins) == len(outs) == 2; steps.append((ins, outs))
    for k, (a, b, d) in enumerate(E):
        lo, hi = sorted((o[a], o[b]+K*d)); i = -(hi//K)
        while K*i+lo < 0: pend.append((k, i)); i += 1
    assert len(pend) == N; slot = {e: i for i, e in enumerate(pend)}; G = []
    for j in range(M):
        for ins, outs in steps:
            a, b = [slot.pop((k, i+j)) for k, i in ins]; G.append((a, b)); slot[outs[0][0], outs[0][1]+j] = a; slot[outs[1][0], outs[1][1]+j] = b
    return N, G, [slot[k, i+M] for k, i in pend], len(S)

if __name__ == '__main__':
    lat, h, M = sys.argv[1], tuple(map(int, sys.argv[2].split(','))), int(sys.argv[3]); N, G, perm, ns = gates(lat, h, M)
    print(lat, *h, N, M, ns, len(G)); print(*[f'{a} {b}' for a, b in G]); print(*perm)
