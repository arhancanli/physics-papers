# explicit_spins.py WALK_TWO WORKFILE - the coverings of small patches written out as states of the actual spins 1/2; all their scalar products are compared with the matrix of walk_two.cpp.
# One hexagon of the star lattice has 24 spins. One triangle of the lattices (2,0), (2,1), (4,0) has 6, 12, 12 spins.
import itertools, math, subprocess, sys
import numpy as np, scipy.sparse as sp
STEP = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
kind = lambda p: (p[0] - p[1]) % 3
place = lambda p: (p[0] + p[1] / 2, p[1] * math.sqrt(3) / 2)
def neighbours(v):                                               # anticlockwise, by angle
    out = [(v[0] + a, v[1] + b) for a, b in STEP if kind((v[0] + a, v[1] + b)) == 1 - kind(v)]
    angle = lambda u: math.atan2(place(u)[1] - place(v)[1], place(u)[0] - place(v)[0]) % (2 * math.pi)
    return sorted(out, key=lambda u: round(angle(u), 9))
def gram(patch, l, k):
    V = [(0, 0)] if patch == "tri" else sorted((-1 + a, b) for a, b in STEP)
    E = []; at = {}
    for v in V:
        at[v] = []
        for u in neighbours(v):
            e = (v, u) if kind(v) == 0 else (u, v)
            if e not in E: E.append(e)
            at[v].append(E.index(e))
    legs = [i for i, e in enumerate(E) if (e[0] in at) != (e[1] in at)]; spin = {}
    for i in range(len(E)):
        for p in range(l): spin["chain", i, p] = len(spin)
    for v in V:
        for s in range(3):
            for p in range(2 * k): spin["side", v, s, p] = len(spin)
    end = lambda i, v: spin["chain", i, 0 if E[i][0] == v else l - 1]
    states = {}
    for bits in itertools.product((0, 1), repeat=len(E)):        # 1: both end spins of the chain are paired inside their triangles (l even)
        if any(sum(bits[i] for i in at[v]) % 2 for v in V): continue
        pairs = []
        for i in range(len(E)):
            row = [spin["chain", i, p] for p in range(l)]; row = row[1:-1] if bits[i] else row; pairs += list(zip(row[::2], row[1::2]))
        for v in V:
            for s in range(3):
                i, j = at[v][s], at[v][(s + 1) % 3]; row = [spin["side", v, s, p] for p in range(2 * k)]
                if bits[i] and bits[j]: row = [end(i, v)] + row + [end(j, v)]
                pairs += list(zip(row[::2], row[1::2]))
        free = [(q, spin["chain", i, 0 if E[i][0] not in at else l - 1]) for q, i in enumerate(legs) if bits[i]]
        assert sorted([x for p in pairs for x in p] + [x for _, x in free]) == list(range(len(spin)))
        for up in itertools.product((0, 1), repeat=len(free)):   # 1: up
            if 2 * sum(up) != len(free): continue
            idx = np.array([sum(1 << x for (_, x), u in zip(free, up) if u)], dtype=np.int64); amp = np.array([2.0 ** (-len(pairs) / 2)])
            for x, y in pairs: idx = np.concatenate([idx | 1 << x, idx | 1 << y]); amp = np.concatenate([amp, -amp])
            label = (sum(1 << q for q, _ in free), sum(1 << q for (q, _), u in zip(free, up) if u)); states.setdefault(label, []).append((idx, amp))
    names = sorted(states); I = np.concatenate([i for n in names for i, _ in states[n]]); A = np.concatenate([a for n in names for _, a in states[n]]); J = np.concatenate([np.full(len(i), c) for c, n in enumerate(names) for i, _ in states[n]])
    _, r = np.unique(I, return_inverse=True); M = sp.csr_matrix((A, (r, J))); return names, (M.T @ M).toarray() / len(states[names[0]]), len(spin)
bad = 0
for patch, l, k in (("hex", 2, 0), ("tri", 2, 0), ("tri", 2, 1), ("tri", 4, 0)):
    names, G, spins = gram(patch, l, k)
    subprocess.run([sys.argv[1], patch, str(l), str(k), "-", "-", "matrix", sys.argv[2]], check=True, capture_output=True)
    raw = open(sys.argv[2], "rb").read(); D, L = np.frombuffer(raw, dtype=np.int32, count=2); lab = np.frombuffer(raw, dtype=np.uint32, count=2 * D, offset=8).reshape(D, 2); H = np.frombuffer(raw, dtype=np.float64, offset=8 + 8 * D).reshape(D, D)
    where = {tuple(int(z) for z in x): i for i, x in enumerate(lab)}; order = [where[n] for n in names]; diff = abs(H[np.ix_(order, order)] - G).max(); ok = len(names) == D and diff < 1e-12; bad += not ok
    print("RESULT %s of the lattice (%d,%d): %d spins, %d labels with S_z = 0, all %d scalar products, largest difference %.0e %s" % ({"hex": "hexagon", "tri": "triangle"}[patch], l, k, spins, D, D * D, max(diff, 1e-16), "OK" if ok else "FAIL"))
sys.exit(bad)
