# norm_one.py l,k ... - the norm bound for the lattices L(l,k), patch of 13 triangles, program one.
# For every difference X of two coverings: T_X = maximum over the leg patterns of the mean over the 8 coverings D of 2^(closed strands - bonds/2 + strands with both free ends in one layer/2).
# eta = (sum of T_X with X at w and not at n) / (1 - sum of T_X with X not at w and not at n), eta0 = the same without the condition at n. All terms decrease if l grows by 2 or k grows by 1.
import sys
import numpy as np
nb = lambda v: [(1, v[1], v[2]), (1, v[1] - 1, v[2]), (1, v[1], v[2] - 1)] if v[0] == 0 else [(0, v[1], v[2]), (0, v[1] + 1, v[2]), (0, v[1], v[2] + 1)]
face = lambda x, y: [(0, x, y), (1, x, y), (0, x + 1, y), (1, x + 1, y - 1), (0, x + 1, y - 1), (1, x, y - 1)]
V = list(dict.fromkeys(v for f in ((0, 0), (1, 0), (0, 1)) for v in face(*f))); w, n = (0, 1, 0), (1, 1, 0); assert len(V) == 13 and n in nb(w)
E = []; at = {v: [] for v in V}
for v in V:
    for u in nb(v):
        e = (v, u) if v[0] == 0 else (u, v)
        if e not in E: E.append(e)
        at[v].append(E.index(e))
legs = [i for i, (a, b) in enumerate(E) if a not in at or b not in at]; assert len(E) == 24 and len(legs) == 9
def solutions(target):                                           # all bit patterns on the edges with sum = target[v] at every vertex v
    rows = [(sum(1 << e for e in at[v]), target[v]) for v in V]; piv = []
    for b in range(24):
        c = [i for i in range(len(piv), 13) if rows[i][0] >> b & 1]
        if c:
            i = len(piv); rows[i], rows[c[0]] = rows[c[0]], rows[i]
            for j in range(13):
                if j != i and rows[j][0] >> b & 1: rows[j] = (rows[j][0] ^ rows[i][0], rows[j][1] ^ rows[i][1])
            piv.append(b)
    S = [sum(1 << piv[i] for i in range(13) if rows[i][1])]
    for b in range(24):
        if b not in piv:
            z = 1 << b | sum(1 << piv[i] for i in range(13) if rows[i][0] >> b & 1); S += [s ^ z for s in S]
    return np.array(S, dtype=np.int64)
X = solutions({v: 0 for v in V}); assert len(X) == 2 ** 11
def run(l, k):
    odd = l % 2 == 1; D = solutions({v: 1 if odd and v[0] == 1 else 0 for v in V})      # bit = end spin at A used; at B: the opposite for odd l
    use = {v: np.stack([(D >> e & 1) if v[0] == 0 or not odd else 1 - (D >> e & 1) for e in at[v]]) for v in V}; assert all((u.sum(0) % 2 == 0).all() for u in use.values())
    legpart = D & sum(1 << e for e in legs); order = np.argsort(legpart, kind="stable"); assert len(set(legpart)) == 256
    outer = {e: (D >> e & 1) if E[e][1] in at or not odd else 1 - (D >> e & 1) for e in legs}                     # the outer end spin of the leg is free or not
    step, rest, step0, rest0 = 0., 0., 0., 0.
    for x in X.tolist():
        if x == 0: continue
        on = [v for v in V if any(x >> e & 1 for e in at[v])]; sides = np.zeros(len(D), dtype=int)
        for v in on:
            own = np.array([x >> e & 1 for e in at[v]])[:, None]; u = use[v]; sides += np.where((u.sum(0) == 0) | (u == own).all(0), 1, 2)    # sides of the triangle used in one of the two layers
        bonds = (2 * k + 1) * sides + (l - 1) * bin(x).count("1"); left = set(on); closed = 0; caps = np.zeros(len(D), dtype=int)
        while left:
            stack = [left.pop()]; ends = []
            while stack:
                v = stack.pop()
                for e in at[v]:
                    if x >> e & 1:
                        if e in legs: ends.append(e)
                        for u in E[e]:
                            if u in left: left.discard(u); stack.append(u)
            if ends: caps += outer[ends[0]] == outer[ends[1]]
            else: closed += 1
        T = (2. ** (closed - bonds / 2 + caps / 2))[order].reshape(256, 8).mean(1).max(); atw, atn = any(x >> e & 1 for e in at[w]), any(x >> e & 1 for e in at[n])
        if atw: step0 += T
        else: rest0 += T
        if not atn:
            if atw: step += T
            else: rest += T
    eta, eta0 = step / (1 - rest), step0 / (1 - rest0); f, f0 = 2 * eta / (1 + eta), 2 * eta0 / (1 + eta0)
    print("RESULT norm l %d k %d: eta %.5f 31f %.4f | nothing closed: eta0 %.5f 31f0 %.4f" % (l, k, eta, 31 * f, eta0, 31 * f0), "OK" if rest0 < 1 and 31 * f < 1 and 31 * f0 < 1 else "FAIL")
for a in sys.argv[1:]: run(*map(int, a.split(",")))
