"""Objects of the statement: kagome torus, packings, weights, circuit (list of gates), amplitude formula, exact sums.
Qubits: u_x = x (becomes the occupation n_x), d_x = N+x (label: used in the down triangle), s_x = 2N+x (0 up, 1 down), h_x = 3N+x (helper)."""
import math, sys, resource, itertools
import numpy as np
U = np.uint64
CLUSTER = {12: ((2, 0), (0, 2)), 18: ((3, 0), (0, 2)), 24: ((3, -1), (-1, 3)), 240: ((4, 0), (0, 2)), 27: ((3, 0), (0, 3))}   # 24 = tilted torus, 240 = 4 x 2 cells

def peak(limit=280):
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1 << 20 if sys.platform == "darwin" else 1 << 10)
    if m > limit: print("STOP: memory", round(m), "MB"); sys.exit(3)
    return m

class Kagome:
    def __init__(s, key):
        v, w = CLUSTER[key]; det = abs(v[0] * w[1] - v[1] * w[0]); D = v[0] * w[1] - v[1] * w[0]
        def red(c):      # representative of a cell modulo the two vectors
            a = math.floor((c[0] * w[1] - c[1] * w[0]) / D + 1e-9); b = math.floor((v[0] * c[1] - v[1] * c[0]) / D + 1e-9)
            return (c[0] - a * v[0] - b * w[0], c[1] - a * v[1] - b * w[1])
        cells = sorted({red((i, j)) for i in range(-8, 9) for j in range(-8, 9)}); assert len(cells) == det
        ix = {c: i for i, c in enumerate(cells)}; S = lambda c, q: 3 * ix[red(c)] + q
        s.N = 3 * det; s.M = det; s.up = [tuple(S(c, q) for q in range(3)) for c in cells]
        s.dn = [(S((i, j), 0), S((i - 1, j), 1), S((i, j - 1), 2)) for i, j in cells]
        s.hexa = [(S((i, j), 1), S((i, j), 2), S((i, j + 1), 0), S((i, j + 1), 1), S((i + 1, j), 2), S((i + 1, j), 0)) for i, j in cells]
        s.bonds = [(t[a], t[(a + 1) % 3], k) for k, tr in ((0, s.up), (1, s.dn)) for t in tr for a in range(3)]
        s.tri = [(0, t) for t in s.up] + [(1, t) for t in s.dn]     # triangle 0 = root, an up triangle, left open
        at = {}
        for T, (k, t) in enumerate(s.tri):
            for x in t: at[x, k] = T
        s.at = at; seen = {0}; lay = [0]; s.child = {}; order = []    # breadth-first spanning tree; child[x] = (child triangle, kind)
        while lay:
            new = []
            for T in lay:
                for x in s.tri[T][1]:
                    k = s.tri[T][0]; O = at[x, 1 - k]
                    if O not in seen: seen.add(O); new.append(O); s.child[x] = (O, 1 - k); order.append(x)
            lay = new
        s.order = order[::-1]; s.out = [x for x in range(s.N) if x not in s.child]
        assert len(seen) == 2 * det and len(s.out) == det + 1
        assert all(len(set(h)) == 6 for h in s.hexa)
        s.valid = [i for i, (x, z, k) in enumerate(s.bonds) if not (k == 0 and x in s.up[0])]    # bonds outside the root triangle

def weights(T, y):
    """w[x] = (used up, used down, empty), normalised as in the circuit"""
    w = np.zeros((T.N, 3)); n = math.sqrt(2 + y); m = math.sqrt(1 + y)
    for x in T.out: w[x] = (1 / n, 1 / n, math.sqrt(y) / n)
    for x, (_, k) in T.child.items(): w[x, k] = 1.; w[x, 1 - k] = 1 / m; w[x, 2] = math.sqrt(y) / m
    return w

def circuit(T, y, singlet_signs=True):
    """stages: ('G', gate) or ('B', target, [gates]); gates: ry(q,angle), zy(c,t,angle) = Ry(+-angle) for c = 0, 1, cx(c,t), cz(c,t)"""
    N = T.N; C = []; th = 2 * math.atan2(1, math.sqrt(y)) if y > 0 else math.pi; lab = lambda k, x: x + N * k
    def rest(c, t): C.append(("B", t, [("ry", t, th / 2), ("zy", c, t, th / 2)]))
    for x in T.out: C.append(("B", x, [("ry", x, 2 * math.atan2(1, math.sqrt(1 + y)))])); rest(x, N + x)
    for x in T.order:
        t, k = T.child[x]
        for z in T.tri[t][1]:
            if z != x: C.append(("G", ("cx", lab(k, z), lab(k, x))))
        rest(lab(k, x), lab(1 - k, x))
    def sand(c1, c2, t, ctl, al, be, ga):
        C.append(("B", t, [("ry", t, -al), ("zy", c1, t, -be), ("zy", c2, t, -ga), ("cz", ctl, t), ("zy", c2, t, ga), ("zy", c1, t, be), ("ry", t, al)]))
    p = math.pi
    for j, (k, t) in enumerate(T.tri):
        if j == 0: continue
        L = [lab(k, x) for x in t]; a, b, c = [x + (3 if k else 2) * N for x in t]
        if singlet_signs: C.append(("G", ("cz", L[0], L[2])))
        C.append(("B", a, [("ry", a, -p / 4), ("zy", L[0], a, p / 4)])); sand(L[0], a, b, L[1], -p / 8, -3 * p / 8, p / 4); sand(a, b, c, L[2], 0., p / 4, p / 4)
    for x in range(N): C.append(("G", ("cx", 3 * N + x, 2 * N + x)))
    for x in range(N): C.append(("G", ("cx", N + x, x)))
    return C

def flat(C): return [g for st in C for g in (st[2] if st[0] == "B" else [st[1]])]
def two(C): return sum(g[0] != "ry" for g in flat(C))
def depth(C):
    t = {}; per = {}
    for g in flat(C):
        if g[0] == "ry": continue
        l = max(t.get(g[1], 0), t.get(g[2], 0)) + 1; t[g[1]] = t[g[2]] = l; per[l] = per.get(l, 0) + 1
    return max(per), per

def amp(T, w, n, s, d):
    """amplitude of the labelled state for arrays (N, shots) of bits; 0 if the pattern is not a packing"""
    u = n ^ d; A = np.where(n == 1, np.where(d == 1, w[:, 1:2], w[:, 0:1]), w[:, 2:3]).prod(0) * ((d == 1) <= (n == 1)).all(0) * ((s == 1) <= (n == 1)).all(0)
    for j, (k, t) in enumerate(T.tri):
        L = (d if k else u)[list(t)]; S = s[list(t)]
        if j == 0: A = A * ((L == 1) * (S == 1) == 0).all(0); continue
        f = (L.sum(0) == 0) * 1.
        for a in range(3):
            b = (a + 1) % 3; f = f + ((L[a] + L[b] == 2) & (L.sum(0) == 2)) * (S[a] != S[b]) * (1. - 2. * S[a]) / math.sqrt(2)
        A = A * f
    return A

class Sums:
    """exact sums over packings (classical partition function), q states per site, by contraction of triangle tensors"""
    def __init__(s, T, W, up, dn, root):
        s.T = T; s.W = W; s.t = [root if j == 0 else (dn if k else up) for j, (k, _) in enumerate(T.tri)]; s.path = None
    def __call__(s, fix={}):
        a = []
        for j, (k, t) in enumerate(s.T.tri):
            X = s.t[j]
            if k == 0:
                v = [s.W[x] * (fix[x] if x in fix else 1.) for x in t]; X = X * v[0][:, None, None] * v[1][None, :, None] * v[2][None, None, :]
            a += [X, list(t)]
        if s.path is None: s.path = np.einsum_path(*a, [], optimize=("greedy", 4e6))[0]
        return float(np.einsum(*a, [], optimize=s.path))
def even(q, f):
    X = np.zeros((q,) * 3)
    for i in itertools.product(range(q), repeat=3): X[i] = f(i)
    return X
def rsums(T, w):
    g = lambda k: even(3, lambda i: sum(a == k for a in i) in (0, 2)); return Sums(T, w ** 2, g(0), g(1), np.ones((3,) * 3))
E0 = np.array([0., 0., 1.])
def find_y(T, dl):
    a, b = 1e-4, 4.
    for _ in range(40):
        y = math.sqrt(a * b); S = rsums(T, weights(T, y)); Z = S(); h = sum(S({x: E0}) for x in range(T.N)) / Z / T.N
        a, b = (y, b) if h < dl else (a, y)
    return y
