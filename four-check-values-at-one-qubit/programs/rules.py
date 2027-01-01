# Checks for "Add the four check values at one qubit". Needs numpy only. Usage: python3 rules.py [seconds for the search in part 1]
# qubits = points (x,y) of a square grid with periods L(1,1), L(1,-1); faces: even = X check, odd = Z check; nearest neighbours share a corner of a star or plaquette
import itertools, math, random, resource, sys, time
import numpy as np
T = float(sys.argv[1]) if len(sys.argv) > 1 else 40.
rng = np.random.default_rng(1); random.seed(1); bad = 0
def ok(name, cond, info=""):
    global bad; bad += (not cond); print(("ok   " if cond else "FAILED ") + name, info, flush=True)
# ---------- 1. theorem 1 in random and optimised instances
I2 = np.eye(2); X = np.array([[0, 1], [1, 0]], complex); Z = np.diag([1, -1]).astype(complex); Y = 1j * X @ Z
def kron(*a):
    r = np.eye(1)
    for m in a: r = np.kron(r, m)
    return r
def rc(*s): return rng.normal(size=s) + 1j * rng.normal(size=s)
def haar(n): q, r = np.linalg.qr(rc(n, n)); return q * (np.diag(r) / abs(np.diag(r)))
# order of the six qubits: a1 a1' k1 | k2 a2' a2.   W acts on a1,a2 (X,Y parts, so Z anticommutes); S on a1 a1' k1 k2, S' on k1 k2 a2' a2
def value(p):
    psi = np.kron(p[0] / np.linalg.norm(p[0]), p[1] / np.linalg.norm(p[1]))
    psi = np.einsum('ab,ibj->iaj', p[2], psi.reshape(4, 4, 4)).reshape(-1)          # any unitary on the rest K = k1 k2
    M = p[3] / np.linalg.norm(p[3], 2)                                               # W = sum M_ij O_i x O_j
    W = sum(M[i, j] * np.kron([X, Y][i], [X, Y][j]) for i in (0, 1) for j in (0, 1)); W = W / max(1e-9, np.linalg.norm(W, 2))
    f = psi.reshape(2, 16, 2); w = np.einsum('akb,abcd,ckd->', f.conj(), W.reshape(2, 2, 2, 2), f).real
    t = psi.reshape(2, 8, 4); u = np.einsum('a,ij,ajb->aib', [1, -1], p[4], t).reshape(-1)     # S  = Z(a1) V(a1',k1,k2)
    t = psi.reshape(4, 8, 2); v = np.einsum('b,ij,ajb->aib', [1, -1], p[5], t).reshape(-1)     # S' = Z(a2) V'(k1,k2,a2')
    return abs(np.vdot(u, v)) + abs(w)
def expi(n, e): h = rc(n, n); h = h + h.conj().T; l, q = np.linalg.eigh(h * e); return (q * np.exp(1j * l)) @ q.conj().T
def new(): return [rc(8), rc(8), haar(4), rng.normal(size=(2, 2)), haar(8), haar(8)]
top = 0; n = 0; t0 = time.time()
while time.time() - t0 < T:
    p = new(); best = value(p); e = .5
    for it in range(2500):
        q = [p[0] + e * rc(8), p[1] + e * rc(8), p[2] @ expi(4, e / 3), p[3] + e * rng.normal(size=(2, 2)), p[4] @ expi(8, e / 4), p[5] @ expi(8, e / 4)]
        k = rng.integers(0, 6); q = [q[i] if (i == k or it % 3 == 0) else p[i] for i in range(6)]; b = value(q); n += 1
        if b > best: p, best = q, b
        elif it % 40 == 39: e = max(e * .85, .004)
    top = max(top, best)
ok("theorem 1: |<B>|+|<W>| <= 1, hill climbing", top < 1 + 1e-9, "%d states, largest %.5f" % (n, top))
b = .3; th = math.acos(math.sqrt(b)) / 2 + math.pi / 4
print("     equality: product state of two qubits, <XX>=%.4f <ZZ>=%.4f" % (math.sin(2 * th) ** 2, math.cos(2 * th) ** 2)); print("     control: Bell pair across the two halves gives 1+1=2")
# ---------- 2. geometry of the torus and of two-layer circuits
class Torus:
    def __init__(s, L):
        s.L = L; s.V = sorted({s.r(x, y) for x in range(-2 * L, 2 * L) for y in range(-2 * L, 2 * L)}); s.nb = {q: [s.r(q[0] + a, q[1] + b) for a, b in ((1, 0), (0, 1), (-1, 0), (0, -1))] for q in s.V}
    def r(s, x, y):
        u, v = x + y, x - y; L2 = 2 * s.L; u %= L2; v %= L2; x, y = (u + v) // 2, (u - v) // 2; return (x, y) if x < s.L * 2 else (x - L2, y)
    def face(s, x, y): return frozenset(s.r(x + a, y + b) for a in (0, 1) for b in (0, 1))
for L in range(3, 9):
    G = Torus(L); F = {G.face(*q): (q[0] + q[1]) % 2 for q in G.V}; A = [f for f in F if F[f] == 0]; B = [f for f in F if F[f] == 1]
    g1 = len(G.V) == 2 * L * L == len(F) and {len(a & b) for a in A for b in B} <= {0, 2} and all(len(set(G.nb[q])) == 4 for q in G.V)
    links = [(c, d, [f for f in F if c in f and d in f]) for c in G.V for d in G.nb[c]]
    g2 = all(len(fs) == 2 and F[fs[0]] != F[fs[1]] and not any(y in G.nb[x] for x in fs[0] - fs[1] for y in fs[1] - fs[0]) for c, d, fs in links)
    g3 = all((c[0] + c[1]) % 2 != (d[0] + d[1]) % 2 for c, d, fs in links)
    ok("geometry L=%d: faces share 0 or 2 qubits, no gate joins p-s with s-p, two kinds of qubits" % L, g1 and g2 and g3)
# all second and first layers around one qubit: outputs that share an input with c
def shared(G, c, nb):
    res = 0; N = lambda q: nb[q] + [q]                            # partner, or q itself if idle
    for m1c in N(c):
        for m2c in N(c):
            for m2m1 in ([m1c] + [z for z in nb[m1c]] if m1c != c else [m2c]):
                if m1c != c and ((m2m1 == c) != (m2c == m1c) or (m2m1 == m2c and m2c != c and m2m1 != m1c and m1c != c)): continue
                for m1m2 in (N(m2c) if m2c != c else [m1c]):
                    if m2c != c and ((m1m2 == c) != (m1c == m2c) or (m1m2 == m1c and m1c != c and m1c != m2c)): continue
                    for last in (N(m1m2)): res = max(res, len(set(G.nb[c]) & {m1c, m2c, m2m1, m1m2, last}))
    return res
G = Torus(6); far = {q: G.nb[q] + [G.r(q[0] + a, q[1] + b) for a, b in ((1, 1), (1, -1), (-1, 1), (-1, -1))] for q in G.V}
ok("two layers: a qubit shares an input with at most 3 of its 4 neighbours", shared(G, (0, 0), G.nb) == 3); print("     control: with diagonal gates as well:", shared(G, (0, 0), far))
# random two-layer circuits: for every link without common input the splitting A1|A2|K of the proof is built and tested, and z(c)<=3
def matching(G, full):
    M = {}; E = [(a, b) for a in G.V for b in G.nb[a]]; random.shuffle(E)
    for a, b in E:
        if a not in M and b not in M and random.random() < full: M[a] = b; M[b] = a
    return M
tested = ring = 0; good = True
for trial in range(400):
    G = Torus(random.choice((3, 4, 5))); M1, M2 = matching(G, random.choice((1, .8))), matching(G, random.choice((1, .8)))
    if trial % 4 == 0:                                            # plant rings of 8 and 12 qubits, both layers closed on them
        w = random.choice(([(0,0),(1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1)], [(0,0),(1,0),(1,1),(2,1),(2,2),(1,2),(0,2),(-1,2),(-1,1),(-1,0),(-1,-1),(0,-1)])); w = [G.r(*q) for q in w]
        if len(set(w)) == len(w):
            for M in (M1, M2):
                for q in w:
                    if q in M and M[q] not in w: del M[M[q]]
                    M.pop(q, None)
            k = len(w)
            for i in range(0, k, 2): M1[w[i]] = w[i+1]; M1[w[i+1]] = w[i]; M2[w[i+1]] = w[(i+2) % k]; M2[w[(i+2) % k]] = w[i+1]
    src = {q: min(q, M1.get(q, q)) for q in G.V}; blk = {q: min(q, M2.get(q, q)) for q in G.V}
    wires = {}
    for q in G.V: wires.setdefault(blk[q], []).append(q)          # wire q runs from source src[q] into block blk[q]
    faces = {G.face(*q): (q[0] + q[1]) % 2 for q in G.V}
    inp = {q: {src[w] for w in wires[blk[q]]} for q in G.V}
    for c in G.V:
        free = [d for d in G.nb[c] if not inp[c] & inp[d]]; good &= len(free) >= 1
        for d in free:
            p, s = [f for f in faces if c in f and d in f]
            WB = {blk[q] for q in s}; Ww = [w for b in WB for w in wires[b]]; A1 = {w for w in Ww if src[w] in inp[c]}; A2 = set(Ww) - A1; K = set(G.V) - set(Ww)
            S = set(wires[blk[c]]); pr = {q for q in p if blk[q] != blk[c]}; Sp = {w for q in pr for w in wires[blk[q]]}
            good &= S <= A1 and Sp <= (A2 | K) and not {src[w] for w in A1} & {src[w] for w in A2}
            good &= len({q for q in p if blk[q] == blk[c]} & s) == 1 and len(pr & s) == 1; tested += 1
            pin = set().union(*(inp[q] for q in p - {c, d})) ; ring += bool(pin & inp[c]) and bool(pin & inp[d])
ok("two layers: splitting of the proof holds for every link without common input, one at every qubit", good, "%d links, %d of them joined through other qubits" % (tested, ring))
# ---------- 3. groups: largest sum of the checks at one qubit c if c is entangled with k-1 others only. Two checks whose parts inside the group of c anticommute have |x|+|z| <= 1.
def best(checks, c, k):                                            # checks = list of (kind, set of qubits); all groups G of size k that contain c
    V = sorted(set().union(*(f for _, f in checks)) - {c}); top = 0
    for g in itertools.combinations(V, k - 1):
        G = set(g) | {c}; cl = [(i, j) for i, (a, f) in enumerate(checks) for j, (b, h) in enumerate(checks) if a < b and len(f & h & G) % 2]
        for r in range(len(checks), top, -1):                      # the largest set of checks without a clash (bipartite graph: also the largest value of the linear program)
            if any(not any(i in S and j in S for i, j in cl) for S in map(set, itertools.combinations(range(len(checks)), r))): top = r; break
    return top
c = (0, 0); sq = [(0, {(0,0),(1,0),(1,1),(0,1)}), (1, {(0,0),(-1,0),(-1,1),(0,1)}), (0, {(0,0),(-1,0),(-1,-1),(0,-1)}), (1, {(0,0),(1,0),(1,-1),(0,-1)})]
def colour(n1, n2, n3):                                            # three faces at c with n1, n2, n3 qubits; a=(f1,f2), b=(f1,f3), d=(f2,f3)
    f1 = {'c', 'a', 'b'} | {'1%d' % i for i in range(n1 - 3)}; f2 = {'c', 'a', 'd'} | {'2%d' % i for i in range(n2 - 3)}; f3 = {'c', 'b', 'd'} | {'3%d' % i for i in range(n3 - 3)}
    return [(k, f) for f in (f1, f2, f3) for k in (0, 1)]
tab = {'square lattice, four checks': ([best(sq, c, k) for k in range(1, 6)], [2, 2, 3, 3, 4]), 'boundary qubit, three checks': ([best(sq[:3], c, k) for k in range(1, 4)], [2, 2, 3]), 'boundary qubit, two checks': ([best(sq[:2], c, k) for k in (1, 2)], [1, 2]),
       'colour code 6.6.6, six checks': ([best(colour(6, 6, 6), 'c', k) for k in range(1, 8)], [3, 4, 4, 4, 4, 5, 6]), 'colour code 4.8.8, six checks': ([best(colour(4, 8, 8), 'c', k) for k in range(1, 8)], [3, 4, 4, 4, 4, 5, 6])}
for n, (got, want) in tab.items(): ok("groups, " + n, got == want, "largest sum for groups of 1, 2, ... qubits: %s" % got)
# ---------- 4. examples that reach the bounds
# groups on every second face of one kind (stabilised by Z^4 and all XX): that face is 1, all faces of the other kind are 1
G = Torus(4); tiles = [G.face(*q) for q in G.V if (q[0] + q[1]) % 2 == 1 and q[0] % 2 == 0]; part = sorted(q for t in tiles for q in t) == G.V
val = {}
for q in G.V:
    f = G.face(*q); val[f] = (1. if f in tiles else 0.) if (q[0] + q[1]) % 2 else float(all(len(f & t) % 2 == 0 for t in tiles))
ok("groups of four on every second plaquette: mean 3/4, sum 3 at every qubit", part and abs(sum(val.values()) / len(val) - .75) < 1e-12 and all(abs(sum(v for f, v in val.items() if q in f) - 3) < 1e-12 for q in G.V))
print("number of FAILED checks:", bad, " peak memory %.0f MB" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6)); sys.exit(bad > 0)
