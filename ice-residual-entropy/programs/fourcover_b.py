"""Second program for the five spectral radii of Section 8 (equation (8.2)); it shares no code with fourcover.py and uses nothing of the other files.
Own lattice (hexagonal ice from real coordinates, bond length 1), own order of the oxygens (random search), full arrays with one axis per pending bond.
Q = Ih network modulo G = {x + 2y + 2z = 0}. For a positive integer vector u: T u <= c u on all states gives radius <= c; T u >= c u on the states with
half of the arrows up gives radius >= c.  The vector comes from floating point; T u and the comparison with c are done in 64-bit integers."""
import itertools, math, random, sys
from fractions import Fraction as F
import numpy as np
h = (1, 2, 2); a, c = math.sqrt(8/3), 8/3
T = np.array([[a, 0, 0], [a/2, a*math.sqrt(3)/2, 0], [0, 0, c]]); p = (T[0]+T[1])/3
S = np.array([[0, 0, 0], [0, 0, 1.], p+[0, 0, 4/3], p+[0, 0, 7/3]]); ns = len(S); hd = lambda d: sum(x*y for x, y in zip(h, d))
nb = [[(j, d) for d in itertools.product(range(-2, 3), repeat=3) for j in range(ns) if abs(np.linalg.norm(S[j]+np.dot(d, T)-S[i])-1) < 1e-6] for i in range(ns)]
assert all(len(l) == 4 for l in nb)
rnd = random.Random(7); best = None                  # times o_i such that every oxygen has two earlier and two later neighbours
for _ in range(20000):
    o = [rnd.uniform(-3, 3) if i else 0. for i in range(ns)]
    if all(sum(o[j]+hd(d) < o[i] for j, d in nb[i]) == 2 for i in range(ns)):
        N = sum(abs(o[j]+hd(d)-o[i]) for i in range(ns) for j, d in nb[i])/2
        if best is None or N < best[0]-1e-9: best = (N, o)
N, o = round(best[0]), best[1]

def transfer(phis):
    """phis: the parities of (x, y, z) that number the sheets. Number of pending bonds, gates of one cell, slot of every bond after one cell."""
    G = list(itertools.product((0, 1), repeat=len(phis))); n = N*len(G); t0 = min(o)-1e-9; pend = []; gates = []
    lab = lambda d: tuple(sum(x*y for x, y in zip(f, d)) % 2 for f in phis); add = lambda g, v: tuple((x+y) % 2 for x, y in zip(g, v))
    def key(i, m, g, j, d):                          # the bond as a pair of oxygens (type, cell, sheet) with its translation, the same from both ends
        A, B = (i, m, g), (j, m+hd(d), add(g, lab(d))); return (A, B, d) if A < B else (B, A, tuple(-x for x in d))
    events = sorted((o[i]+m, i, m) for i in range(ns) for m in range(-20, 22))
    for tm, i, m in events:
        if tm < t0: pend += [key(i, m, g, j, d) for g in G for j, d in nb[i] if o[j]+m+hd(d) >= t0]
    assert len(pend) == len(set(pend)) == n; slot = {k: q for q, k in enumerate(pend)}
    for tm, i, m in events:
        if t0 <= tm < t0+1:
            for g in G:
                low, up = ([key(i, m, g, j, d) for j, d in nb[i] if (o[j]+m+hd(d) < tm) == w] for w in (True, False)); assert len(low) == len(up) == 2
                s, t = slot.pop(low[0]), slot.pop(low[1]); gates.append((s, t)); slot[up[0]] = s; slot[up[1]] = t
    return n, gates, [slot[tuple((x[0], x[1]+1, x[2]) for x in k[:2])+(k[2],)] for k in pend]

def step(x, n, gates, perm):
    x = x.reshape((2,)*n)
    for s, t in gates:
        i = [slice(None)]*n; j = [slice(None)]*n; i[s] = 0; i[t] = 1; j[s] = 1; j[t] = 0
        z = x[tuple(i)]+x[tuple(j)]; x[tuple(i)] = z; x[tuple(j)] = z
    return np.ascontiguousarray(np.transpose(x, perm))

def bound(name, phis, printed, upper, steps):
    n, gates, perm = transfer(phis); up = np.zeros((2,)*n, np.int8)
    for ax in range(n): up += np.arange(2, dtype=np.int8).reshape([2 if i == ax else 1 for i in range(n)])
    use = np.ones(up.shape, bool) if upper else up == n//2; x = use.astype(np.float32 if n > 20 else np.float64)
    for _ in range(steps):
        x = step(x, n, gates, perm)
        if upper: x /= np.array([x[up == k].max() for k in range(n+1)])[up]       # each number of up arrows on its own scale
        else: x /= x.max()
    del up; x *= 2**30; np.rint(x, out=x); u = x.astype(np.int32); del x; np.maximum(u, 1, out=u); u *= use       # u <= 2^30
    v = step(u.astype(np.int64), n, gates, perm); u, v = u[use].astype(np.int64), v[use]; assert int(v.max()) < 2**47 and len(gates) <= 16      # 16 gates: at most 2^30 * 2^16
    c = int(F(printed)*10**4); left, right = 10**4*v, c*u; ok = bool(np.all(left <= right) if upper else np.all(left >= right))
    q = v/u; k = int(q.argmax() if upper else q.argmin())
    print(f'  {name}: {n} pending bonds, {len(u)} states, radius {"<=" if upper else ">="} {printed}: {"proved" if ok else "NOT PROVED"} (extreme quotient {v[k]/u[k]:.4f})', flush=True)
    return ok
y, z, s = (0, 1, 0), (0, 0, 1), (0, 1, 1)
ok = [bound('base      ', [], '6.1072', False, 80), bound('two, y    ', [y], '30.0016', True, 200), bound('two, z    ', [z], '31.2449', True, 200),
      bound('two, y+z  ', [s], '30.7545', True, 200), bound('four      ', [y, z], '773.89', False, 50)]
r = F('773.89')*F('6.1072')**2/(F('30.0016')*F('31.2449')*F('30.7545')); print(f'  773.89 * 6.1072^2 / (30.0016 * 31.2449 * 30.7545) = {math.floor(r*10**7)/10**7} > 1.0012: {r > F("1.0012")}')
good = all(ok) and r > F('1.0012'); print('RESULT four-fold covers, second program: all five bounds of (8.2)' if good else 'FAILED'); sys.exit(not good)
