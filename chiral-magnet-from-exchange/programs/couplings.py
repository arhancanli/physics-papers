"""Writes down the whole magnet of the paper, one cell with all bonds that start there, and checks: 422 spins 1/2 per cell, every J_ij >= 0,
finite range, each pair of tetrahedra joined by one link, no mediator tied to two swaps. The three small parameters are ILLUSTRATIVE numbers:
nothing is claimed about the size at which the proof starts to work. Control that must fail: without the common constant in each link some J_ij is negative."""
import collections, itertools, sys
import numpy as np
bad = 0
def check(name, ok, *info):
    global bad; bad += not ok; print("ok  " if ok else "BAD ", name, *info, flush=True)
x, lA, lB, lC = 1.0, .1, .1, .02
shift = lambda s, d: (s[0], s[1] + d[0], s[2] + d[1])              # a site is (name, cell a, cell b)
def norm(sites):                                                  # smallest translate, for counting terms once per cell
    d = (-min(s[1] for s in sites), -min(s[2] for s in sites)); return tuple(sorted(shift(s, d) for s in sites))
# ---- strings of the target: coefficient, letters {site: letter}, swap (pair of spin sites) or None
H = []; tri = [(f"u{i}", 0, 0) for i in range(3)], [(f"d{i}", 0, 0) for i in range(3)]; bonds = []
for T in tri:
    for i in range(3): bonds.append((T[i], T[(i + 1) % 3], (i + 2) % 3, 1.0))
for i, d in enumerate(((0, 0), (1, 0), (0, 1))): bonds.append((tri[0][i], shift(tri[1][i], d), i, x))
t_ = lambda s: ("t" + s[0], s[1], s[2]); s_ = lambda s: ("s" + s[0], s[1], s[2])
for j, k, a, J in bonds:
    L = "XYZ"[a]; H += [(2 * J, {t_(j): L, t_(k): L}, (s_(j), s_(k))), (-J, {t_(j): L, t_(k): L}, None)]
for n, T in zip("ud", tri): H.append((-.5, {("o" + n, 0, 0): "Y", t_(T[0]): "X", t_(T[1]): "Y", t_(T[2]): "Z"}, None))
# ---- round A
A, nA = [], 0
for c, le, sw in H:
    ys = [s for s in le if le[s] == "Y"]; rest = {s: l for s, l in le.items() if l != "Y"}
    assert len(ys) in (0, 2)
    if not ys: A.append((lA**2 * c, le, sw)); continue
    m = (f"mA{nA}", 0, 0); nA += 1; g = (abs(c) / 2) ** .5; eps = -np.sign(c); A.append((-.5, {m: "Z"}, None))
    A.append((lA * g, {m: "X", **{s: "X" for s in ys}, **{s: l for s, l in rest.items() if l == "X"}}, sw))
    A.append((-lA * g * eps, {m: "X", **{s: "Z" for s in ys}, **{s: l for s, l in rest.items() if l == "Z"}}, None))
size = lambda le, sw: len(le) + (sw is not None)
check("after round A: no Y, at most four letters and one swap", all("Y" not in le.values() and size(le, sw) <= 4 for _, le, sw in A), "strings per cell", len(A))
# ---- round B
def build(sign):
    B, nB, sw4 = [], 0, []
    for c, le, sw in A:
        if size(le, sw) <= 2 and not (sw and le): B.append((lB**4 * c, le, sw)); continue
        g = (abs(c) / 96) ** .25; letters = [({s: l}, None) for s, l in le.items()] + ([({}, sw)] if sw else []); letters += [({}, None)] * (4 - len(letters))
        if sw: sw4.append((g, sw))
        for e in itertools.product((1, -1), repeat=3):
            e += (1,)
            if np.prod(e) != np.sign(c): continue
            m = (f"mB{nB}", 0, 0); nB += 1; B.append((-.5, {m: "Z"}, None))
            for ei, (l1, s1) in zip(e, letters): B.append((lB * g * ei, {m: "X", **l1}, s1))
    done = set()                                                  # counterterm: pairs of strings whose swaps share one spin
    for (i, (g, s)), (j, (h, t)) in itertools.product(enumerate(sw4), repeat=2):
        for d in itertools.product(range(-2, 3), repeat=2):
            t1 = tuple(shift(z, d) for z in t)
            if len(set(s) & set(t1)) != 1: continue
            key = frozenset(((i, d == (9, 9), norm(s + t1)), (j, False, norm(s + t1))))
            if key in done: continue
            done.add(key); a, b = (set(s) ^ set(t1)); c, = set(s) & set(t1)
            for p in ((a, c), (b, c), (a, b)): B.append((sign * lB**4 * 8 * g * g * h * h, {}, p))
    return B, nB, len(done)
E3 = np.array([[1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]) / 2; u = np.array([[0, 1], [3**.5 / 2, -.5], [-3**.5 / 2, -.5]])
def magnet(sign, shift_links=True):
    low = lambda J: J - J.min() if shift_links else J
    B, nB, nc = build(sign); f, M, mix, bare = collections.defaultdict(lambda: np.zeros(2)), {}, collections.defaultdict(float), collections.defaultdict(float)
    for c, le, sw in B:
        ss = sorted(le)
        if sw and not le: bare[norm(sw)] += c
        elif sw: (m,) = ss; d = (-m[1], -m[2]); mix[(shift(m, d),) + tuple(sorted(shift(z, d) for z in sw))] += c; assert le[m] == "X"
        elif len(ss) == 1: f[ss[0][0]]["XZ".index(le[ss[0]])] += c
        elif len(ss) == 2:
            k = norm(ss); d = (k[0][1] - ss[0][1], k[0][2] - ss[0][2]); a, b = ss
            if shift(a, d) != k[0]: a, b = b, a
            M.setdefault(k, np.zeros((2, 2)))["XZ".index(le[a]), "XZ".index(le[b])] += c
    med = collections.Counter(k[0] for k in mix); J = collections.defaultdict(float)
    qubits = {s[0] for _, le, _ in B for s in le}
    for (m, i, j), c in mix.items():
        Mv = np.array([2 * c, 0]); c0 = max((u @ Mv).max(), 0); Jk = np.sqrt(np.maximum(c0 - u @ Mv, 0)) @ E3; Jk = low(Jk); f[m[0]] += np.array([c / 2, 0]) - .75 * Mv
        for k in range(4):
            for z in (i, j): J[norm(((m[0] + f".{k}",) + m[1:], z))] += lC * Jk[k]
        J[norm((i, j))] += lC**2 * 2 * c0
    for k, b in bare.items(): J[k] += lC**2 * 2 * b
    for q in qubits:
        for i, j in itertools.combinations(range(4), 2): J[((q + f".{i}", 0, 0), (q + f".{j}", 0, 0))] += 1 + (lC**2 * 4 / 3 * f[q] @ u[j - 1] if i == 0 else 0)
    for (a, b), m in M.items():
        W = 8 / 3 * u @ m @ u.T; c = max(W.max(), 0); Jk = E3.T @ np.sqrt(np.maximum(c - W, 0)) @ E3; Jk = low(Jk)
        for i, j in itertools.product(range(4), repeat=2): J[norm(((a[0] + f".{i}",) + a[1:], (b[0] + f".{j}",) + b[1:]))] += lC * Jk[i, j]
    spins = {s[0] for k in J for s in k}
    return J, len(qubits), len(spins), nB, nc, max(med.values())
J, nq, n, nB, nc, mm = magnet(1); v = np.array([w for w in J.values() if abs(w) > 1e-18])
check("mediators: 8 in round A, 88 in round B; 104 qubits per cell", nA == 8 and nB == 88 and nq == 104, nA, nB, nq)
check("422 spins 1/2 per cell", n == 422 == 4 * nq + 6, n)
check("no mediator is tied to two swaps", mm == 1); check("counterterm: 18 pairs of overlapping swaps per cell", nc == 18, nc)
check("every J_ij >= 0", min(J.values()) >= 0, "%d bonds per cell, values from %.1e to %.3f (illustrative parameters x, lA, lB, lC = %s)" % (len(v), v.min(), v.max(), (x, lA, lB, lC)))
check("finite range", max(max(abs(k[0][1] - k[1][1]), abs(k[0][2] - k[1][2])) for k in J) <= 1, "at most", max(max(abs(k[0][1] - k[1][1]), abs(k[0][2] - k[1][2])) for k in J), "cell")
J2 = magnet(1, False)[0]; check("   control: without the common constant in the links (which acts as zero on singlets) some couplings are negative", min(J2.values()) < 0, "smallest %.1e" % min(J2.values()))
print("ALL PASSED" if not bad else "SOME BAD"); sys.exit(bad > 0)
