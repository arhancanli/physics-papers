#!/usr/bin/env python3
"""Program 2, written separately from spins.py: real dimer coverings of the kagome torus, found by backtracking.
 A  counts, Lemma 2.1, the loops of the flips, the facts used for Theorem 1.1(b), alternating signs
 B  theta_0, theta and w as sums of absolute Walsh coefficients of the functions on all coverings, against the closed formulas
 C  Table 1 again with 50-digit decimal numbers
 D  spectrum in every sector (the sectors are found as connected components)
usage: dimers.py          all parts, last line RESULT dimers ok
       dimers.py control  three altered statements; every one must be refused, the program then ends with status 1"""
import sys
from collections import Counter, deque
from decimal import Decimal as Dec, getcontext, ROUND_FLOOR
import numpy as np
from scipy.sparse import csr_matrix, diags
from scipy.sparse.linalg import eigsh
from cases import CASES
getcontext().prec = 50
errors = 0
def report(ok, name, more=""):
    global errors; errors += not ok
    print("%s %s %s" % ("ok  " if ok else "FAIL", name, more), flush=True)

class Kagome:
    """cell (x,y) has the sites 0, 1, 2 at 0, a/2, b/2; up triangle = the three sites of one cell"""
    def __init__(g, A, B):
        g.A, g.B, g.N = A, B, A * B; S = lambda x, y, s: 3 * (x % A + A * (y % B)) + s; cells = [(x, y) for y in range(B) for x in range(A)]
        g.triangles = [(S(x, y, 0), S(x, y, 1), S(x, y, 2)) for x, y in cells] + [(S(x, y, 0), S(x - 1, y, 1), S(x, y - 1, 2)) for x, y in cells]
        g.hexagons = [(S(x, y, 1), S(x, y, 2), S(x, y + 1, 0), S(x, y + 1, 1), S(x + 1, y, 2), S(x + 1, y, 0)) for x, y in cells]
        g.of = [[] for _ in range(3 * g.N)]
        for i, t in enumerate(g.triangles):
            for p in t: g.of[p].append(i)
        g.corner, g.tip = [], []
        for h in g.hexagons:                                          # triangles that share two sites with the hexagon, and their third sites
            c = [i for i, t in enumerate(g.triangles) if len(set(t) & set(h)) == 2]; assert len(c) == 6 and len(set(h)) == 6
            g.corner.append(c); g.tip.append([(set(g.triangles[i]) - set(h)).pop() for i in c])
        g.near = [[k for k in range(g.N) if k != h and set(g.hexagons[k]) & set(g.hexagons[h])] for h in range(g.N)]
        assert all(len(a) == 6 for a in g.near)
        g.cover()
    def cover(g):
        n = 3 * g.N; where = [-1] * n; out = []
        def go(p):                                                    # where[p] = triangle that holds the dimer of site p
            while p < n and where[p] >= 0: p += 1
            if p == n: out.append(sum((where[q] < g.N) << q for q in range(n))); return
            for i in g.of[p]:
                for q in g.triangles[i]:
                    if q != p and where[q] < 0: where[p] = where[q] = i; go(p + 1); where[p] = where[q] = -1
        go(0); g.code = np.array(sorted(out), dtype=np.int64); assert len(set(out)) == len(out)
        up = lambda p: (g.code >> p) & 1 == 1
        g.k = [sum((up(p) == (i < g.N)).astype(int) for p, i in zip(g.tip[h], g.corner[h])).astype(np.int8) for h in range(g.N)]
        g.flip = []
        for h in g.hexagons:
            c = g.code ^ sum(1 << p for p in h); j = np.searchsorted(g.code, c); assert (g.code[np.minimum(j, len(c) - 1)] == c).all(); g.flip.append(j.astype(np.int32))
        lab = -np.ones(len(g.code), int); g.parts = []
        for s in range(len(lab)):
            if lab[s] < 0:
                part = np.array([s]); lab[s] = len(g.parts); front = part
                while len(front):
                    front = np.unique(np.concatenate([f[front] for f in g.flip])); front = front[lab[front] < 0]; lab[front] = len(g.parts); part = np.concatenate([part, front])
                g.parts.append(np.sort(part))
    def dimers(g, c):
        up = [(int(g.code[c]) >> p) & 1 for p in range(3 * g.N)]
        return {frozenset(p for p in t if up[p] == (i < g.N)) for i, t in enumerate(g.triangles)} - {frozenset()}
    def walsh(g, f):
        """sum of absolute coefficients in the characters of the group of arrow changes, and the constant coefficient"""
        diff = [int(c ^ g.code[0]) for c in g.code]; lead = {}; gens = []
        for d in diff:
            r = d
            while r and r.bit_length() in lead: r ^= lead[r.bit_length()]
            if r: lead[r.bit_length()] = r; gens.append(d)
            if len(gens) == g.N + 1: break
        cur = np.array([g.code[0]])
        for d in gens: cur = np.concatenate([cur, cur ^ d])
        a = f[np.searchsorted(g.code, cur)].astype(float); m = 1
        while m < len(a): a = a.reshape(-1, 2, m); a = np.stack([a[:, 0] + a[:, 1], a[:, 0] - a[:, 1]], 1); m *= 2; a = a.reshape(-1)
        a /= len(a); return a[0], np.abs(a).sum()
    def levels(g, part, t, v):
        pos = np.full(len(g.code), -1); pos[part] = np.arange(len(part)); t = np.array(t, float); v = np.array(v, float)
        H = diags(sum(v[k[part] // 2] for k in g.k)).tocsr(); r = np.arange(len(part))
        for k, f in zip(g.k, g.flip): H = H - csr_matrix((t[k[part] // 2], (r, pos[f[part]])), shape=H.shape)
        return np.sort(eigsh(H, k=3, which="SA", tol=1e-10, return_eigenvectors=False, v0=1 + 0.001 * np.sin(1.0 * r)))

def constants(t, v, m=Dec(0), drop_triples=False):
    dec = lambda q: Dec(q.numerator) / Dec(q.denominator) if hasattr(q, "numerator") and not isinstance(q, float) else Dec(repr(float(q)))
    t = [dec(q) for q in t]; u = [dec(q) - p for p, q in zip(t, v)]; e = [(j * m).exp() for j in range(4)]
    single = t[0] + 5 * t[1] - 5 * t[2] - t[3]; pair = lambda f: f[0] - f[1] - f[2] + f[3]; triple = lambda f: f[0] - 3 * f[1] + 3 * f[2] - f[3]
    a = (t[0] + 15 * t[1] + 15 * t[2] + t[3]) / 32; tt = 0 if drop_triples else 1
    return (a, abs(a) + (6 * e[1] * abs(single) + 15 * e[2] * abs(pair(t)) + (3 * e[2] + 7 * e[3]) * abs(triple(t))) / 32,
            (9 * e[2] * abs(pair(u)) + tt * (3 * e[2] + 7 * e[3]) * abs(triple(u))) / 32)
def bound(t, v, m=Dec(0)):
    a, b, w = constants(t, v, m)
    if 2 * a <= b: return None
    G = lambda y: 2 * a * y - b * (y.exp() - 1); hi = (2 * a / b).ln(); lo = Dec(0)
    if G(hi) <= w: return None
    if w == 0: return 4 * (2 * a - b), 2 * Dec(0)
    for _ in range(130):
        y = (lo + hi) / 2
        if G(y) >= w: hi = y
        else: lo = y
    return 4 * (2 * a - b * hi.exp()), 2 * (w + b * (hi.exp() - 1))
def size(t, v):
    """smallest even L found with splitting bound <= half of the gap bound; the rate m by golden section on the needed length"""
    g = bound(t, v)[0]
    if bound(t, v)[1] == 0: return 0
    def need(m):
        b = bound(t, v, m)
        if b is None: return None
        L = Dec(2)
        for _ in range(200):                                          # fixed point of m L = ln(2 L^2 b / g)
            M = max((2 * b[1] * L * L / g).ln() / m, 2 / m)
            if abs(M - L) < Dec("1e-9"): break
            L = M
        return L
    lo, hi = Dec("1e-7"), Dec(2)
    while hi - lo > Dec("1e-9"):                                      # end of the interval of m with a bound
        c = (lo + hi) / 2
        if bound(t, v, c) is None: hi = c
        else: lo = c
    a, b = Dec("1e-7"), lo
    for _ in range(80):
        p, q = a + (b - a) * Dec("0.382"), a + (b - a) * Dec("0.618")
        if need(p) <= need(q): b = q
        else: a = p
    L = need((a + b) / 2); n = max(4, int(L) + 1); return n + n % 2

def main():
    rng = np.random.default_rng(11)
    for A, B in ((3, 4), (4, 4)):
        g = Kagome(A, B); N = g.N; tag = "%dx%d" % (A, B)
        report(len(g.code) == 2 ** (N + 1) and [len(p) for p in g.parts] == [2 ** (N - 1)] * 4, "A %s: 2^(N+1) coverings in four sectors" % tag, str(len(g.code)))
        report((sum(g.k) == 3 * N).all(), "A %s: the k_h add up to 3N in every covering" % tag)
        c = Counter(g.k[0].tolist()); report([32 * c[j] for j in (0, 2, 4, 6)] == [m * len(g.code) for m in (1, 15, 15, 1)], "A %s: 1, 15, 15, 1 loops" % tag)
        ok = True
        for c in rng.integers(0, len(g.code), 60):
            for h in range(N): a, b = g.dimers(c), g.dimers(g.flip[h][c]); ok &= len(a) == len(b) == 3 * N // 2 and len(a - b) == len(b - a) == 3 + g.k[h][c] // 2
        report(ok, "A %s: a flip moves 3 + k/2 dimers" % tag)
        ok = all((g.k[u][s] <= 4).all() and (g.k[u][g.flip[h]][s] == g.k[u][s]).all() and (g.k[h][g.flip[u]][s] == 4).all() for h in range(N) for s in [g.k[h] == 6] for u in g.near[h])
        few = max(int(sum((g.k[h] == 6).astype(int) for h in g.near[u]).max()) for u in range(N)); report(ok and few == 2, "A %s: facts (i) to (iii) and at most two neighbours with k = 6" % tag)
        sign = [1 - 2 * ((k // 2) % 2) for k in g.k]; anti = lambda h, u: sign[h] * sign[u][g.flip[h]] * sign[u] * sign[h][g.flip[u]]
        report(all((anti(h, u) == (-1 if u in g.near[h] else 1)).all() for h in range(N) for u in range(N) if u != h), "A %s: with signs (-1)^n neighbouring flips anticommute, others commute" % tag)
        dev = 0.0
        for _ in range(5):
            t = rng.uniform(0.2, 2, 4).round(3); v = rng.uniform(-1, 1, 4).round(3); a, b, w = map(float, constants(t, v))
            c0, c1 = g.walsh(t[g.k[0] // 2]); d0, d1 = g.walsh(sum((v - t)[k // 2] for k in g.k)); dev = max(dev, abs(c0 - a), abs(c1 - b), abs((d1 - abs(d0)) / N - w))
        report(dev < 1e-10, "B %s: theta_0, theta, w from the coverings" % tag, "largest difference %.0e" % dev)
        worst = 9.0
        for name, t, v in CASES:
            e = [g.levels(p, t, v) for p in g.parts]; gap = min(x[1] - x[0] for x in e); worst = min(worst, gap / float(bound(t, v)[0]))
            print("GAP %s %-15s %.4f splitting %.1e" % (tag, name, gap, max(x[0] for x in e) - min(x[0] for x in e)), flush=True)
        report(worst >= 1 - 1e-9, "D %s: gap in every sector at least the bound" % tag, "smallest quotient %.3f" % worst)
        for t, low in (([4, 3, 2, 1], 4), ([3, 2, 1, 0], 8 / 7)):
            e = [g.levels(p, t, [0] * 4) for p in g.parts]; report(all(abs(x[0] + N * (t[0] + t[3]) / 2) < 1e-7 and x[1] - x[0] >= low for x in e), "D %s t = %s: energy and gap of Theorem 1.1" % (tag, t), "gap %.4f" % min(x[1] - x[0] for x in e))
    for name, t, v in CASES:
        g3 = bound(t, v)[0].quantize(Dec("0.001"), rounding=ROUND_FLOOR); print("ROW %-15s %.4f %.4f %.4f %s %d" % ((name,) + constants(t, v) + (g3, size(t, v))), flush=True)

def control():
    g = Kagome(3, 4); sign = [1 - 2 * ((k // 2) % 2) for k in g.k]; u = g.near[0][0]
    report((sign[0] * sign[u][g.flip[0]] == sign[u] * sign[0][g.flip[u]]).all(), "control 1: flips with alternating signs commute")
    t, v = [1.2, 0.9, 1.0, 0.7], [0.5, -0.2, 0.1, 0.3]; d0, d1 = g.walsh(sum((np.array(v) - t)[k // 2] for k in g.k))
    report(abs((d1 - abs(d0)) / g.N - float(constants(t, v, drop_triples=True)[2])) < 1e-10, "control 2: w without the ten triples")
    e = g.levels(g.parts[0], [3, 2, 1, 0], [0] * 4); report(e[1] - e[0] >= 4.5, "control 3: gap at t = (3,2,1,0) at least 4.5", "(gap %.4f)" % (e[1] - e[0]))

if __name__ == "__main__":
    if sys.argv[1:] == ["control"]:
        control(); print("CONTROLS REFUSED %d of 3" % errors); sys.exit(1 if errors == 3 else 0)
    main(); print("RESULT dimers " + ("FAILED" if errors else "ok")); sys.exit(bool(errors))
