"""Program C.  usage: python3 -I verify_c.py certificate.json shift      (shift rational, e.g. 1/50000; 16 sites only)

Integer arithmetic only.  Written for a separate check of the certificate; it shares no code with programs A and B.
  (a) the images of X under the symmetry group of the lattice (generated from a few elements) add up to 4 sum_p h_p;
  (b) X kills (five singlets) x (any configuration of the six other sites);
  (c) X + Pi >= shift.  In each of the 8 sectors of S_z = 0 let M be the integer matrix of 32 den (X + Pi - shift) in the
      basis of unnormalised orbit sums.  An approximate Cholesky factor, multiplied by K = 2^17 and rounded, gives an
      integer matrix C (a guess that needs no trust; Q and R in the paper are M and C here).  E = K^2 M - C C^T is computed exactly.  If E is diagonally dominant with
      nonnegative diagonal, then E >= 0 and M >= 0.
Exit code 0 and "VERIFY_C OK" if all three hold; exit code 1 otherwise."""
import itertools
import json
import sys
from fractions import Fraction as F

import numpy as np


def fail(reason):
    print("VERIFY_C FAIL:", reason)
    sys.exit(1)


cert = json.load(open(sys.argv[1]))
den, r, c0 = int(cert["den"]), F(cert["ratio"]), int(cert["identity"])
P = [tuple(p) for p in cert["patch"]]
ix = {p: i for i, p in enumerate(P)}
n = len(P)
T = [(tuple(sorted(tuple(sorted(((e[0], e[1]), (e[2], e[3])))) for e in m)), int(k)) for m, k in cert["terms"]]
if n != 16 or len(ix) != 16 or len({m for m, _ in T}) != len(T) or any(len({s for e in m for s in e}) != 2 * len(m) for m, _ in T):
    fail("input")

# ---------------------------------------------------------------- (a)
# an isometry is (a,b,c,d,e,f): (x,y) -> (ax+by+e, cx+dy+f)
ap = lambda f, p: (f[0] * p[0] + f[1] * p[1] + f[4], f[2] * p[0] + f[3] * p[1] + f[5])


def comp(f, g):
    (a, b, c, d, e, h), (A, B, C, D, E, H) = f, g
    return (a * A + b * C, a * B + b * D, c * A + d * C, c * B + d * D, a * E + b * H + e, c * E + d * H + h)


def mate(p):
    x, y = p
    if (x - y) % 2 == 0:
        s = 1 if x % 2 == 0 else -1
        return (x + s, y + s)
    s = 1 if x % 2 == 1 else -1
    return (x + s, y - s)


keeps = lambda f: all(mate(ap(f, p)) == ap(f, mate(p)) for p in itertools.product(range(2), range(2)))
candidates = [(0, -1, 1, 0, a, b) for a in (0, 1) for b in (0, 1)] + [(0, 1, 1, 0, 0, 0)] + [(-1, 0, 0, 1, a, b) for a in (0, 1) for b in (0, 1)]
gens = [g for g in candidates if keeps(g)]
group = {(1, 0, 0, 1, 0, 0)}
while True:
    new = {f[:4] + (f[4] % 2, f[5] % 2) for f in (comp(g, h) for g in gens for h in group)} | group
    if new == group:
        break
    group = new
if len(group) != 8 or not all(keeps(g) for g in group):
    fail("(a) group")


def canon(m):
    a = min(min(e) for e in m)
    s = (a[0] // 2 * 2, a[1] // 2 * 2)
    return tuple(sorted(tuple(sorted((p[0] - s[0], p[1] - s[1]) for p in e)) for e in m))


S, W = {}, {}
for m, k in T:
    for g in group:
        q = canon([[ap(g, p) for p in e] for e in m])
        S[q] = S.get(q, 0) + k
for x, y in ((0, 0), (1, 1)):  # the two dimer squares of a cell
    corner = [(x, y), (x + 1, y), (x + 1, y + 1), (x, y + 1)]
    for i in range(4):
        q = canon([[corner[i], corner[(i + 1) % 4]]])
        W[q] = W.get(q, 0) + 4 * r / 2
    q = canon([[corner[0], corner[2]] if mate(corner[0]) == corner[2] else [corner[1], corner[3]]])
    W[q] = W.get(q, 0) + F(4, 2)
if any(F(S.get(q, 0), den) != W.get(q, 0) for q in set(S) | set(W)) or F(8 * c0, den) != 8 * (F(1, 2) - r):
    fail("(a) lattice identity")
print(f"(a) exact: {len(S)} classes, {len(W)} belong to the Hamiltonian, {len(S) - len(W)} cancel")

# ---------------------------------------------------------------- (b)
inner = [(ix[p], ix[mate(p)]) for p in P if mate(p) in ix and p < mate(p)]
outer = [i for i in range(n) if all(i not in e for e in inner)]
if len(inner) != 5:
    fail("five inner dimers expected")


def swp(q, pairs):
    for i, j in pairs:
        x = ((q >> i) ^ (q >> j)) & 1
        q = q ^ ((x << i) | (x << j))
    return q


q = np.arange(1 << n, dtype=np.int64)
PM = [([(ix[a], ix[b]) for a, b in m], k) for m, k in T]
amp = np.ones(1 << n, dtype=np.int64)
for a, b in inner:
    amp *= ((q >> a) & 1) - ((q >> b) & 1)
label = sum(((q >> o) & 1) << i for i, o in enumerate(outer))
sup = np.nonzero(amp)[0]
acc = np.zeros((64, 1 << n), dtype=np.int64)
np.add.at(acc, (label[sup], sup), c0 * amp[sup])
for pairs, k in PM:
    np.add.at(acc, (label[sup], swp(sup, pairs)), k * amp[sup])
if acc.any():
    fail("(b) kernel")
print(f"(b) exact: all components vanish for {len(acc)} states of the outer sites")
del acc

# ---------------------------------------------------------------- (c)
st = np.array(sorted(sum(1 << i for i in o) for o in itertools.combinations(range(n), n // 2)), dtype=np.int64)
N = len(st)
pos = np.full(1 << n, -1)
pos[st] = np.arange(N)
full, syms = dict(T), []
for g in group:
    for a, b in itertools.product(range(-6, 7, 2), repeat=2):
        f = g[:4] + (g[4] + a, g[5] + b)
        if all(ap(f, p) in ix for p in P) and {tuple(sorted(tuple(sorted(ap(f, p) for p in e)) for e in m)): k for m, k in T} == full:
            syms.append([ix[ap(f, p)] for p in P])
if len(syms) != 4 or any([s[s[i]] for i in range(n)] != list(range(n)) for s in syms):
    fail("(c) four symmetries of the patch expected")
moved = [pos[sum(((st >> i) & 1) << j for i, j in enumerate(s))] for s in syms if s != list(range(n))][:2]
flip = pos[(1 << n) - 1 - st]
elements = []
for a, b, z in itertools.product((0, 1), repeat=3):
    p = np.arange(N)
    for use, perm in ((a, moved[0]), (b, moved[1]), (z, flip)):
        if use:
            p = perm[p]
    elements.append(((a, b, z), p))
img = np.stack([p for _, p in elements])
rep = img.min(0)
ops = [([], 32 * c0)] + [(pairs, 32 * k) for pairs, k in PM]
ops += [([e for e, u in zip(inner, sub) if u], (-1) ** sum(sub) * den) for sub in itertools.product((0, 1), repeat=5)]


def sector(chi):
    """integer matrix of 32 den (X + Pi) between orbit sums, and the squared norms of the orbit sums"""
    sg = np.array([(-1) ** (chi[0] * a + chi[1] * b + chi[2] * z) for (a, b, z), _ in elements], dtype=np.int64)
    reps = np.unique(rep)
    fix = img[:, reps] == reps[None, :]
    good = ~(fix & (sg[:, None] < 0)).any(0)
    keep = reps[good]
    d = len(keep)
    col, coef = np.full(N, -1), np.zeros(N, dtype=np.int64)
    for h in range(8):
        col[img[h, keep]] = np.arange(d)
        coef[img[h, keep]] = sg[h]
    size = 8 // fix[:, good].sum(0)
    B, cc = np.zeros((d, d), dtype=np.int64), np.arange(d)
    for pairs, k in ops:
        t = pos[swp(st[keep], pairs)]
        m = col[t] >= 0
        np.add.at(B, (col[t][m], cc[m]), k * coef[t][m])
    B = B * size[None, :]
    if not (B == B.T).all() or abs(B).max() >= 2 ** 52:
        fail("(c) integer matrix")
    return B, size


def product(a, b):
    """exact product of integer matrices with entries at most 2^17: all partial sums stay below 2^53"""
    assert abs(a).max() <= 2 ** 17 and abs(b).max() <= 2 ** 17 and a.shape[1] < 2 ** 18
    p = a.astype(float) @ b.astype(float)
    z = p.astype(np.int64)
    assert (z == p).all()
    return z.astype(object)


s = F(sys.argv[2]) * 32 * den
if s.denominator != 1 or s <= 0:
    fail("shift")
s, K, total = int(s), 2 ** 17, 0
for chi in itertools.product((0, 1), repeat=3):
    B, size = sector(chi)
    d = len(size)
    total += d
    M = B - s * np.diag(size)
    try:
        C = np.linalg.cholesky(M.astype(float) - 32 * den * 2e-6 * np.diag(size))
    except np.linalg.LinAlgError:
        fail("(c) positivity")
    Z = np.rint(np.tril(C) * K).astype(np.int64)
    hi = (Z + 2 ** 16) >> 17
    lo = Z - (hi << 17)
    cross = product(hi, lo.T)
    E = M.astype(object) * K ** 2 - (product(hi, hi.T) * 2 ** 34 + (cross + cross.T) * 2 ** 17 + product(lo, lo.T))
    diag = np.array([E[i, i] for i in range(d)], dtype=object)
    off = abs(E).sum(1) - abs(diag)
    if not all(diag >= off):
        fail("(c) not diagonally dominant")
    print(f"    sector {chi}: dimension {d}, X + Pi >= {sys.argv[2]} (integers only)", flush=True)
if total != N:
    fail("(c) dimensions")
print(f"VERIFY_C OK ratio {r} = {float(r)}, S_z=0 dimension {N}, X >= {sys.argv[2]} (1 - Pi), exact integer arithmetic")
