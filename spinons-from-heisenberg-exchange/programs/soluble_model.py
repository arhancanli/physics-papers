#!/usr/bin/env python3
"""The soluble model on the kagome lattice, sections 4 and 8 of the paper.
Exact arithmetic only (integers, fractions, arithmetic modulo one prime for an upper bound of a kernel).
 A  one hexagon with its six legs: cycle, reflection, sign, W~^2 = 1, overlap        (section 4)
 B  one triangle: bracket of H_T against 1 - C_v                                       (Lemma 3)
 C  tori: every triangle at three hexagons; number of ground states over GF(2)        (Lemma 2)
 D  K4 on the sphere: kernel of H_T in every sector of S^z                            (Lemma 3)
 E  seven hexagons: the mean of an operator on the middle one does not see the legs    (Lemma 2)
 F  spin of a disc, one and three arrows at a charged triangle                        (Lemma 8)
Each part has a control that must fail."""
import itertools, random, resource, sys
from fractions import Fraction as Fr
import numpy as np
random.seed(20270101)
bad = []
def say(name, ok, info=""):
    print(("ok    " if ok else "WRONG ") + name + ("   " + info if info else ""), flush=True)
    if not ok: bad.append(name)

# ---------- vectors of singlets: pairs (i,j) oriented, amplitude +1 on up-down, -1 on down-up, no normalisation
def singlets(pairs, n):
    v = np.ones((1,), dtype=np.int64); order = []
    for (i, j) in pairs:
        v = np.multiply.outer(v, np.array([[0, 1], [-1, 0]], dtype=np.int64)); order += [i, j]
    v = v.reshape((2,) * len(order)); return np.transpose(v, np.argsort(order)) if order else v
def permute(v, pairs):                       # product of disjoint swaps
    ax = list(range(v.ndim))
    for i, j in pairs: ax[i], ax[j] = ax[j], ax[i]
    return np.transpose(v, ax)

# ---------- A. hexagon: sites e0..e5, leg i sits at vertex i between e_i and e_(i+1)
def hexagon(orient, legs, twist=False):
    """two arrow patterns for the legs; x_i = 1 if the arrow of e_i points to vertex i, 0 if to vertex i-1"""
    out = []
    for x in itertools.product((0, 1), repeat=6):
        pairs = []; good = True
        for v in range(6):
            inn = [s for s in (("e", v), ("e", (v + 1) % 6), ("l", v))
                   if (s[0] == "l" and legs[v]) or (s == ("e", v) and x[v] == 1)
                   or (s == ("e", (v + 1) % 6) and v != (v + 1) % 6 and x[(v + 1) % 6] == 0)]
            if len(inn) % 2: good = False; break
            if inn:
                a, b = inn
                pairs.append((a, b) if orient[(v, frozenset(inn))] else (b, a))
        if good: out.append((x, pairs))
    return out
def neworient():
    o = {}
    for v in range(6):
        t = [("e", v), ("e", (v + 1) % 6), ("l", v)]
        for p in itertools.combinations(t, 2): o[(v, frozenset(p))] = random.random() < .5
    return o
count = 0; okA = True; signs = []; swaps = {}
for trial in range(4):
    o = neworient(); sg = {}
    for legs in itertools.product((0, 1), repeat=6):
        pats = hexagon(o, legs); k = sum(legs)
        if k % 2: okA &= (len(pats) == 0); continue
        okA &= (len(pats) == 2) and all(a != b for a, b in zip(pats[0][0], pats[1][0]))
        p0, p1 = pats[0][1], pats[1][1]
        sites = sorted({s for p in p0 for s in p}); okA &= sites == sorted({s for p in p1 for s in p}) and len(sites) == 6 + k
        n0 = {}; n1 = {}
        for a, b in p0: n0[a] = b; n0[b] = a
        for a, b in p1: n1[a] = b; n1[b] = a
        cyc = [("e", 0)]; step = 0
        while True:
            nx = (n0 if step % 2 == 0 else n1)[cyc[-1]]; step += 1
            if nx == cyc[0]: break
            cyc.append(nx)
        okA &= len(cyc) == 6 + k                                        # one cycle through all spins
        idx = {s: i for i, s in enumerate(sites)}; m = len(cyc)
        refl = [(idx[cyc[i]], idx[cyc[m - i]]) for i in range(1, m // 2)]
        okA &= len(refl) == (6 + k) // 2 - 1; swaps[k] = len(refl)
        D0 = singlets([(idx[a], idx[b]) for a, b in p0], m); D1 = singlets([(idx[a], idx[b]) for a, b in p1], m)
        R0, R1 = permute(D0, refl), permute(D1, refl)
        s = 1 if (R0 == D1).all() else -1 if (R0 == -D1).all() else 0
        okA &= s != 0 and (R1 == s * D0).all()
        ov = Fr(int((D0 * D1).sum()), 2 ** (m // 2)); okA &= abs(ov) == Fr(2, 2 ** (m // 2)); sg[legs] = (s, 1 if ov > 0 else -1)
        if trial == 0 and k == 2 and sum(legs[:2]) == 2:                # control: reflection that fixes a bond instead of a spin
            wrong = [(idx[cyc[i]], idx[cyc[m - 1 - i]]) for i in range(m // 2)]
            W0 = permute(D0, wrong); ctrlA = not ((W0 == D1).all() or (W0 == -D1).all())
        count += 1
    signs.append(sg)
say("A  hexagon: 32 even leg patterns, 4 random orientations, one cycle, reflection exchanges the pairings", okA, "%d cases, swaps by legs %s" % (count, swaps))
say("A  control: reflection through a bond does not exchange them", ctrlA)

# ---------- B. triangle, 3 arrows and 3 spins: block by block in the arrows
def swapmat(n, i, j):
    M = np.zeros((2 ** n, 2 ** n), dtype=np.int64)
    for s in range(2 ** n):
        b = [(s >> q) & 1 for q in range(n)]; b[i], b[j] = b[j], b[i]; M[sum(x << q for q, x in enumerate(b)), s] = 1
    return M
I8 = np.eye(8, dtype=np.int64); P = {p: swapmat(3, *p) for p in ((0, 1), (0, 2), (1, 2))}
okB = True
for nu in itertools.product((0, 1), repeat=3):                         # everything times 2
    inn = [i for i in range(3) if nu[i]]
    br = (2 * I8 if len(inn) % 2 else 0 * I8) + sum((I8 + P[p] for p in P if nu[p[0]] and nu[p[1]]), 0 * I8)
    C2 = 2 * I8 if not inn else (I8 - P[tuple(inn)] if len(inn) == 2 else 0 * I8)
    d = br - (2 * I8 - C2)
    if len(inn) < 3: okB &= (d == 0).all()
    else: okB &= ((d - 6 * I8) @ (d - 3 * I8) == 0).all()               # eigenvalues 3 and 3/2 of the excess, both > 0
say("B  triangle: bracket = 1 - C_v for 0, 1, 2 arrows, excess 3/2 or 3 for three arrows", okB)
S3 = P[(0, 1)] + P[(0, 2)] + P[(1, 2)]
c3 = P[(0, 1)] @ P[(1, 2)]
say("B  antisymmetriser of three spins 1/2 vanishes (Lemma 4)", (I8 - S3 + c3 + c3.T == 0).all() and not (c3 + c3.T == S3).all(), "control: without the -1 it is false")

# ---------- C. tori
def torus(L1, L2):
    A = lambda i, j: (0, i % L1, j % L2); B = lambda i, j: (1, i % L1, j % L2)
    E = {}
    for i in range(L1):
        for j in range(L2):
            E[(0, i, j)] = (A(i, j), B(i, j)); E[(1, i, j)] = (A(i, j), B(i - 1, j)); E[(2, i, j)] = (A(i, j), B(i, j - 1))
    H = {(i, j): [(0, i, j), (1, (i + 1) % L1, j), (2, (i + 1) % L1, j), (0, (i + 1) % L1, (j - 1) % L2), (1, (i + 1) % L1, (j - 1) % L2), (2, i, j)]
         for i in range(L1) for j in range(L2)}
    return E, H
def gf2rank(rows):
    piv = {}
    for r in rows:
        while r:
            h = r.bit_length() - 1
            if h in piv: r ^= piv[h]
            else: piv[h] = r; break
    return len(piv)
okC = True; info = []
for L1, L2 in ((3, 4), (4, 3), (4, 4), (4, 5), (6, 5), (3, 3), (3, 5), (5, 5)):
    E, H = torus(L1, L2); e = {x: q for q, x in enumerate(E)}; N = L1 * L2
    verts = {}
    for x, (a, b) in E.items(): verts.setdefault(a, []).append(x); verts.setdefault(b, []).append(x)
    at = {v: 0 for v in verts}
    for h, hs in H.items():
        vs = [set(E[x]) for x in hs]; allv = set().union(*vs); okC &= len(allv) == 6 and all(vs[q] & vs[(q + 1) % 6] for q in range(6))
        for v in allv: at[v] += 1
    okC &= all(len(z) == 3 for z in verts.values()) and all(c == 3 for c in at.values())
    # unknown x_e = 1 if the arrow points to the A end; n_v = sum x at A, sum (1+x) at B
    rows = [(sum(1 << e[x] for x in z), 3 * v[0] % 2) for v, z in verts.items()]
    rk = gf2rank([r for r, _ in rows]); aug = gf2rank([(r << 1) | c for r, c in rows]); solv = rk == aug
    rh = gf2rank([sum(1 << e[x] for x in hs) for hs in H.values()])
    states = 2 ** (3 * N - rk - rh) if solv else 0; info.append("%dx%d:%d" % (L1, L2, states)); okC &= states == (4 if N % 2 == 0 else 0)
say("C  tori: three hexagons at each triangle; number of ground states", okC, " ".join(info))

# ---------- D. K4: 6 arrows, 6 spins; faces are triangles; kernel modulo a prime is an upper bound of the kernel over Q
pr = 1000003
ed = list(itertools.combinations(range(4), 2)); eid = {x: q for q, x in enumerate(ed)}
orient = {}
for v in range(4):
    for p in itertools.combinations([q for q, x in enumerate(ed) if v in x], 2): orient[(v, p)] = p if random.random() < .5 else p[::-1]
def into(a, v): return [q for q, x in enumerate(ed) if v in x and (x[0] if not (a >> q) & 1 else x[1]) == v]
faces = [f for f in itertools.combinations(range(4), 3)]
def faceperm(f, a, drop=False):
    """reflection and sign for face f at arrows a, or for the repaired leg pattern if the parity is wrong"""
    hs = [eid[p] for p in itertools.combinations(f, 2)]; mask = sum(1 << q for q in hs)
    legs = {v: eid[tuple(sorted((v, ({0, 1, 2, 3} - set(f)).pop())))] for v in f}
    sol = []
    for flip in (0, 1):
        base = a & ~mask
        if flip: base ^= 1 << legs[f[2]]
        for sub in itertools.product((0, 1), repeat=3):
            b = base | sum(1 << q for q, t in zip(hs, sub) if t)
            if all(len(into(b, v)) % 2 == 0 for v in f): sol.append(b)
        if sol: break
    b0, b1 = sol; assert b0 ^ b1 == mask and len(sol) == 2
    pa = [[orient[(v, tuple(into(b, v)))] for v in f if into(b, v)] for b in (b0, b1)]
    n = [{}, {}]
    for t in (0, 1):
        for i, j in pa[t]: n[t][i] = j; n[t][j] = i
    cyc = [min(hs)]; st = 0
    while True:
        nx = n[st % 2][cyc[-1]]; st += 1
        if nx == cyc[0]: break
        cyc.append(nx)
    m = len(cyc); assert m == len(n[0]); refl = [(cyc[i], cyc[m - i]) for i in range(1, m // 2)]
    ren = {s: i for i, s in enumerate(sorted(cyc))}
    D0, D1 = (singlets([(ren[i], ren[j]) for i, j in p], m) for p in pa); R0 = permute(D0, [(ren[i], ren[j]) for i, j in refl])
    s = 1 if (R0 == D1).all() else -1; assert (R0 == s * D1).all()
    return mask, s, refl
def kernel(nup, wrongsign=False):
    spins = [s for s in range(64) if bin(s).count("1") == nup]; si = {s: q for q, s in enumerate(spins)}; ns = len(spins)
    M = np.zeros((64 * ns, 64 * ns), dtype=np.int64)                    # 2 H_T
    def sw(s, pairs):
        for i, j in pairs:
            if ((s >> i) ^ (s >> j)) & 1: s ^= (1 << i) | (1 << j)
        return s
    for a in range(64):
        fp = [faceperm(f, a) for f in faces]; inn = [into(a, v) for v in range(4)]
        for s in spins:
            c = 64 * si[s] + a
            for w in inn:
                if len(w) % 2: M[c, c] += 2
                for p in itertools.combinations(w, 2): M[c, c] += 1; M[64 * si[sw(s, [p])] + a, c] += 1
            for q, (mask, sg, refl) in enumerate(fp):
                M[c, c] += 2; M[64 * si[sw(s, refl)] + (a ^ mask), c] -= 2 * sg * (-1 if wrongsign and q == 0 else 1)
    assert (M == M.T).all()
    M %= pr; n = len(M); rank = 0
    for col in range(n):
        nz = np.nonzero(M[rank:, col])[0]
        if not len(nz): continue
        r = rank + nz[0]
        if r != rank: M[[rank, r]] = M[[r, rank]]
        M[rank, col:] = M[rank, col:] * pow(int(M[rank, col]), pr - 2, pr) % pr
        rows = rank + 1 + np.nonzero(M[rank + 1:, col])[0]
        M[rows, col:] = (M[rows, col:] - np.outer(M[rows, col], M[rank, col:])) % pr
        rank += 1
    return n - rank
ker = [kernel(u) for u in range(7)]
say("D  K4: kernel of H_T for 0..6 spins up is at most", ker == [0, 0, 0, 1, 0, 0, 0], str(ker))
kw = kernel(3, True); say("D  control: one hexagon term with the wrong sign has no zero state", kw == 0, str(kw))

# ---------- E. flower of seven hexagons in a 7x7 torus, used as a planar patch
E, H = torus(7, 7); cen = (3, 3)
R = [cen] + [h for h in H if h != cen and set(H[h]) & set(H[cen])]
VR = {v for h in R for x in H[h] for v in E[x]}
inner = [x for x in E if set(E[x]) <= VR]; legs = [x for x in E if len(set(E[x]) & VR) == 1]
star = {v: [x for x in E if v in E[x]] for v in VR}
ori = {(v, frozenset(p)): (p if random.random() < .5 else p[::-1]) for v in VR for p in itertools.combinations(star[v], 2)}
def solve(b):
    a = {}                                                            # a[e] = index (0/1) of the end the arrow points to
    for x in legs: t = 0 if E[x][0] in VR else 1; a[x] = t if b[x] else 1 - t
    for x in inner: a[x] = 0
    nodes = sorted(VR); par = {nodes[0]: None}; order = [nodes[0]]
    for v in order:
        for x in star[v]:
            if x in inner:
                w = E[x][0] if E[x][1] == v else E[x][1]
                if w not in par: par[w] = (v, x); order.append(w)
    for v in reversed(order[1:]):
        if sum(E[x][a[x]] == v for x in star[v]) % 2: a[par[v][1]] ^= 1
    return a if sum(E[x][a[x]] == order[0] for x in star[order[0]]) % 2 == 0 else None
def pairing(a):
    out = []
    for v in VR:
        w = [x for x in star[v] if E[x][a[x]] == v]
        if w: out.append(ori[(v, frozenset(w))])
    return out
def overlap(p, q):
    n = {}; m = {}
    for i, j in p: n[i] = (j, 1); n[j] = (i, -1)
    for i, j in q: m[i] = (j, 1); m[j] = (i, -1)
    if set(n) != set(m): return Fr(0)
    seen = set(); val = Fr(1)
    for s in n:
        if s in seen: continue
        c = s; l = 0; sg = 1
        while True:
            seen.add(c); d, t = n[c]; seen.add(d); sg *= t; c, t = m[d]; sg *= t; l += 1
            if c == s: break
        val *= Fr(2 * sg * (-1) ** l, 2 ** l)                          # trace of l factors eps eps = (-1)^l
    return val
def mean(b, op):
    a0 = solve(b)
    if a0 is None: return None
    tot = Fr(0)
    for sub in itertools.product((0, 1), repeat=len(R)):
        a = dict(a0)
        for h, t in zip(R, sub):
            if t:
                for x in H[h]: a[x] ^= 1
        proj, perm, flip = op
        if any(a[x] != t for x, t in proj.items()): continue
        q = [(perm.get(i, i), perm.get(j, j)) for i, j in pairing(a)]; a2 = a
        if flip:
            a2 = dict(a)
            for x in H[cen]: a2[x] ^= 1
        tot += overlap(pairing(a2), q)
    return tot / 2 ** len(R)
c = H[cen]; ops = []
for _ in range(7):
    im = c[:]; random.shuffle(im); ops.append(({x: random.randint(0, 1) for x in random.sample(c, random.randint(0, 2))}, dict(zip(c, im)), False))
for _ in range(5):
    im = c[:]; random.shuffle(im); ops.append(({x: random.randint(0, 1) for x in random.sample(c, random.randint(0, 1))}, dict(zip(c, im)), True))
bs = []
while len(bs) < 14:
    b = {x: random.randint(0, 1) for x in legs}
    if solve(b) is not None: bs.append(b)
okE = (len(VR), len(inner), len(legs)) == (24, 30, 12); vals = []
for op in ops:
    w = {mean(b, op) for b in bs}; okE &= len(w) == 1; vals.append(str(min(w)))
say("E  flower: 12 operators on the middle hexagon, 14 leg patterns, one value each", okE, " ".join(vals))
half = {v for v in VR if v[2] <= 3}                                      # a cut through the whole flower, from edge to edge
cut = [x for x in inner if len(set(E[x]) & half) == 1]; res = set(); cst = True
for b in bs:
    a0 = solve(b); z = set()
    for sub in itertools.product((0, 1), repeat=len(R)):
        a = dict(a0)
        for h, t in zip(R, sub):
            if t:
                for x in H[h]: a[x] ^= 1
        z.add((-1) ** sum(E[x][a[x]] in half for x in cut))
    cst &= len(z) == 1; res |= z
say("E  control: a sign string across the flower, from edge to edge, sees the legs", cst and res == {1, -1}, "values %s" % sorted(res))

# ---------- F. spin of a disc
E, H = torus(4, 5); star = {}
for x, (a, b) in E.items(): star.setdefault(a, []).append(x); star.setdefault(b, []).append(x)
okF = True; ctr = False
for _ in range(400):
    a = {x: random.randint(0, 1) for x in E}; D = set(random.sample(sorted(star), random.randint(1, 20)))
    sig = {x: int(E[x][a[x]] in D) for x in E}; n = {v: sum(E[x][a[x]] == v for x in star[v]) for v in D}
    ins = [x for x in E if set(E[x]) <= D]; bd = [x for x in E if len(set(E[x]) & D) == 1]
    lhs = (-1) ** sum(sig.values()); okF &= lhs == (-1) ** sum(n.values()) == (-1) ** (len(ins) + sum(sig[x] for x in bd))
    ctr |= lhs != (-1) ** sum(sig[x] for x in bd)
say("F  rotation by 2 pi = product of (-1)^n_v = sign of the boundary, 400 arrow patterns and sets", okF); say("F  control: without the number of inner sites it is false", ctr)
def total(v):                                                          # 2 S^z and S^+ on a vector with axes = spins (0 = up)
    n = v.ndim; z = np.zeros_like(v); p = np.zeros_like(v)
    for q in range(n):
        u = np.moveaxis(v, q, 0); zz = np.stack([u[0], -u[1]]); z += np.moveaxis(zz, 0, q)
        pp = np.stack([u[1], 0 * u[0]]); p += np.moveaxis(pp, 0, q)
    return z, p
okS = True; o = neworient()
for legs_ in itertools.product((0, 1), repeat=6):
    for x, pairs in hexagon(o, legs_):
        sites = sorted({s for p in pairs for s in p}); idx = {s: i for i, s in enumerate(sites)}
        z, p = total(singlets([(idx[a], idx[b]) for a, b in pairs], len(sites))); okS &= not z.any() and not p.any()
say("F  the spins that point into six triangles with C_v = 1 form a singlet, 64 cases", okS)
three = np.multiply.outer(np.array([[0, 1], [-1, 0]]), np.array([1, 0])).reshape(8)
say("F  three arrows, one pair in a singlet: sum of the three swaps is 0, spin up 1/2", not (S3 @ three).any() and (total(three.reshape(2, 2, 2))[0].reshape(8) == three).all() and not total(three.reshape(2, 2, 2))[1].any())
up = np.zeros(8, dtype=np.int64); up[0] = 1
say("F  control: three parallel spins have sum of swaps 3", (S3 @ up == 3 * up).all())
# ---------- G. bare overlap <D(a+h)|D(a)> when every triangle is oriented cyclically (only for the estimate of the size)
cy = {}
for v in range(6):
    t = [("e", v), ("e", (v + 1) % 6), ("l", v)]
    for q in range(3): cy[(v, frozenset((t[q], t[(q + 1) % 3])))] = (t[q], t[(q + 1) % 3])
okG = True
for l in itertools.product((0, 1), repeat=6):
    if sum(l) % 2: continue
    pp = []
    for x, pairs in hexagon({q: True for q in cy}, l):
        pp.append([cy[(v, frozenset(p))] for p in pairs for v in range(6) if (v, frozenset(p)) in cy and set(p) <= {("e", v), ("e", (v + 1) % 6), ("l", v)}])
    okG &= overlap(pp[0], pp[1]) == Fr(-(-1) ** (sum(l) // 2), 2 ** (2 + sum(l) // 2))
say("G  cyclic orientation: overlap = -(-1)^(k/2) 2^(-2-k/2) for k legs", okG)
print("peak memory %.0f MB" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2 ** 20)); print("FAILED: " + str(bad) if bad else "ALL CHECKS PASSED"); sys.exit(bool(bad))
