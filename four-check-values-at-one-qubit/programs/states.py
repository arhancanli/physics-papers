# states made by layers of nearest-neighbour gates on a 3x3 block: largest sum of the four checks at the middle qubit. Gate-by-gate ascent (each step replaces a gate by the best one for the linearised value; the value never falls).
import math, random, resource, sys, time
import numpy as np
T = float(sys.argv[1]) if len(sys.argv) > 1 else 30.; rng = np.random.default_rng(2); random.seed(2)
ix = {(x, y): 3 * (x + 1) + y + 1 for x in (-1, 0, 1) for y in (-1, 0, 1)}
F = [[(0,0),(1,0),(1,1),(0,1)], [(0,0),(-1,0),(-1,1),(0,1)], [(0,0),(-1,0),(-1,-1),(0,-1)], [(0,0),(1,0),(1,-1),(0,-1)]]
sg = np.zeros((2,) * 9)
for f in (F[1], F[3]):
    s = np.ones((2,) * 9)
    for q in f: s = s * np.array([1, -1]).reshape([2 if j == ix[q] else 1 for j in range(9)])
    sg += s
def H(t): return sg * t + np.flip(t, [ix[q] for q in F[0]]) + np.flip(t, [ix[q] for q in F[2]])
def app(t, g, ax):
    k = len(ax); return np.moveaxis(np.tensordot(g.reshape((2,) * (2 * k)), t, axes=(tuple(range(k, 2 * k)), ax)), range(k), ax)
def haar(n): q, r = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))); return q
zero = np.zeros((2,) * 9, complex); zero[(0,) * 9] = 1
def ascend(layers, sweeps=150):
    ax = [(ix[q],) for q in ix] + [(ix[a], ix[b]) for l in layers for a, b in l]; g = [haar(2 ** len(a)) for a in ax]; old = -9
    for s in range(sweeps):
        st = [zero]
        for a, u in zip(ax, g): st.append(app(st[-1], u, a))
        val = np.vdot(st[-1], H(st[-1])).real
        if val < old - 1e-9: raise SystemExit("value fell")
        if val - old < 1e-7 and s > 20: break
        old = val; lam = H(st[-1]) + 4 * st[-1]                         # H+4 >= 0: the step is monotone when one gate at a time is changed
        k0 = len(g) - 1
        for k in range(k0, -1, -1):
            a = ax[k]; r = [j for j in range(9) if j not in a]; E = np.tensordot(lam, st[k].conj(), axes=(r, r)) ; order = np.argsort(a)
            n = len(a); E = E.transpose(list(np.argsort(np.argsort(a))) + [n + i for i in np.argsort(np.argsort(a))]).reshape(2 ** n, 2 ** n)
            u, _, v = np.linalg.svd(E); new = u @ v
            g[k] = new; cur = app(st[k], new, a)                       # recompute the state from here on, then the pulled-back vector
            for j in range(k + 1, len(g)): cur = app(cur, g[j], ax[j])
            lam = H(cur) + 4 * cur
            for j in range(len(g) - 1, k - 1, -1): lam = app(lam, g[j].conj().T, ax[j])
    return old
ring = [(0,0),(1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1)]; R = [[(ring[(i+o) % 8], ring[(i+o+1) % 8]) for i in range(0, 8, 2)] for o in (0, 1)]
grid = [(a, b) for a in ix for b in ix if (b[0]-a[0], b[1]-a[1]) in ((1, 0), (0, 1))]
def rm():
    e = grid[:]; random.shuffle(e); u = set(); m = []
    for a, b in e:
        if a not in u and b not in u: m.append((a, b)); u |= {a, b}
    return m
bad = 0
for name, mk, lo, hi in (("one layer, random pairs", lambda: [rm()], 1.99, 2), ("two layers, closed ring of 8", lambda: R if random.random() < .5 else R[::-1], 2, 3), ("two layers, random pairs", lambda: [rm(), rm()], 2.99, 3), ("control, three layers", lambda: [rm(), rm(), rm()], 3.2, 4)):
    t0 = time.time(); m = -9; n = 0
    while time.time() - t0 < T: m = max(m, ascend(mk())); n += 1
    good = lo <= m <= hi + 1e-9; bad += not good; print("ok  " if good else "FAILED", name, "%d starts, largest sum %.5f, expected between %.2f and %g" % (n, m, lo, hi), flush=True)
print("number of FAILED checks:", bad, " peak memory %.0f MB" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6)); sys.exit(bad > 0)
