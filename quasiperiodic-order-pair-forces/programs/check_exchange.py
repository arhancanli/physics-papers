"""Test of the exchange map of Section 6 on random finite systems (n x n columns, H planes, open boundaries).
Checked: the map is an involution, it preserves the islands, the held islands and the rule for the bonds, and the
extended energy changes exactly by - sum beta V(r) d_x d_x' over the pairs (x in a plane of S, x' in a plane of Q or in a held island)."""
import math, random
random.seed(20261225)

def components(cells):
    left, out = set(cells), []
    while left:
        a = left.pop(); comp = {a}; todo = [a]
        while todo:
            i, j = todo.pop()
            for b in ((i+1, j), (i-1, j), (i, j+1), (i, j-1)):
                if b in left:
                    left.remove(b); comp.add(b); todo.append(b)
        out.append(comp)
    return out

def one_system():
    n, H = random.randint(3, 6), random.randint(3, 9)
    g, beta, J, mu = random.uniform(.2, .8), random.uniform(.2, 3), random.uniform(.5, 3), random.uniform(-1, 2)
    V = lambda r: g**r / r**2
    eta = [[random.randint(0, 1) for _ in range(H)] for _ in range(2)]
    noise = random.choice([.03, .1, .3])
    s = [{(i, j, z): eta[c][z] ^ (random.random() < noise) for i in range(n) for j in range(n) for z in range(H)} for c in (0, 1)]
    D = [eta[0][z] - eta[1][z] for z in range(H)]
    A = [z for z in range(H) if D[z]]
    S, inside = set(), random.random() < .5
    for k, z in enumerate(A):
        if k and D[z] == D[A[k-1]]:
            inside = not inside
        if inside:
            S.add(z)
    Q = [z for z in A if z not in S]; gap = [z for z in range(H) if not D[z]]
    d = lambda s, x: s[0][x] - s[1][x]
    eligible = [(z, w) for z in gap for w in range(H) if (w in gap and w > z) or w in Q]
    open_bonds = {(i, j, z, w) for i in range(n) for j in range(n) for (z, w) in eligible
                  if d(s, (i, j, z)) * d(s, (i, j, w)) == -1 and random.random() < 1 - math.exp(-beta * V(abs(z-w)))}
    def islands_and_T(s):
        isl, idx = [], {}
        for z in gap:
            F = [(i, j) for i in range(n) for j in range(n) if s[0][i, j, z] != eta[0][z] or s[1][i, j, z] != eta[1][z]]
            for comp in components(F):
                for (i, j) in comp:
                    idx[i, j, z] = len(isl)
                isl.append((z, frozenset(comp)))
        near, held = [set() for _ in isl], set()
        for (i, j, z, w) in open_bonds:
            a = idx[i, j, z]
            if w in Q:
                held.add(a)
            else:
                b = idx[i, j, w]; near[a].add(b); near[b].add(a)
        todo = list(held)
        while todo:
            for b in near[todo.pop()]:
                if b not in held:
                    held.add(b); todo.append(b)
        T = {(i, j, z) for i in range(n) for j in range(n) for z in S}
        T |= {(i, j, z) for a, (z, c) in enumerate(isl) if a not in held for (i, j) in c}
        held_sites = {(i, j, z) for a, (z, c) in enumerate(isl) if a in held for (i, j) in c}
        return set(isl), T, held_sites
    def energy(s):
        E = 0.
        for c in (0, 1):
            for (i, j, z), a in s[c].items():
                E += beta * J * ((i+1 < n and a != s[c].get((i+1, j, z))) + (j+1 < n and a != s[c].get((i, j+1, z)))) - beta * mu * a
        for i in range(n):
            for j in range(n):
                for z in range(H):
                    for w in range(z+1, H):
                        x, y, v = (i, j, z), (i, j, w), beta * V(w-z)
                        el = (z in gap and (w in gap or w in Q)) or (w in gap and z in Q)
                        if el and d(s, x) * d(s, y) != 0:
                            if (i, j, z, w) in open_bonds or (i, j, w, z) in open_bonds:
                                assert d(s, x) * d(s, y) == -1
                                E -= math.log(1 - math.exp(-v))
                            else:
                                E += v
                        else:
                            E += v * (s[0][x]*s[0][y] + s[1][x]*s[1][y])
        return E
    isl, T, held = islands_and_T(s)
    t = [{x: (s[1-c][x] if x in T else s[c][x]) for x in s[c]} for c in (0, 1)]
    isl2, T2, held2 = islands_and_T(t)
    assert isl == isl2 and T == T2 and held == held2
    assert [{x: (t[1-c][x] if x in T2 else t[c][x]) for x in t[c]} for c in (0, 1)] == s
    expected = 0.
    for (i, j, z) in T:
        if z in S:
            for w in range(H):
                if w in Q or (i, j, w) in held:
                    expected -= beta * V(abs(z-w)) * d(s, (i, j, z)) * d(s, (i, j, w))
    return abs(energy(t) - energy(s) - expected), bool(S) and bool(Q), bool(held)

res = [one_system() for _ in range(1500)]
worst = max(r[0] for r in res)
print(f"systems {len(res)}, with planes of both classes {sum(r[1] for r in res)}, with held islands {sum(r[2] for r in res)}")
print(f"largest defect of the energy identity of Lemma 6.4: {worst:.1e} (floating point)")
print("RESULT", "PASSED" if worst < 1e-9 else "FAILED")
