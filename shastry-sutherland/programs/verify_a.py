"""Program A.  usage: python3 -I verify_a.py certificate.json

Checks a certificate for the Shastry-Sutherland model:
  H(r) - E_D = sum over dimer squares p of h_p(r),   h_p = S_a.S_c + 3/4 + r (S_a+S_c).(S_b+S_d),
  X = c_0 + sum_M c_M P_M   on a patch of sites (P_M = product of the swaps of the pairs in M).
It tests
  (a) exactly:  the sum of the images of X under the 8 point operations and the translations (2Z)^2 is 4 sum_p h_p;
  (b) exactly:  X kills (singlets on the inner dimers of the patch) x (anything on its other sites);
  (c) X + Pi - s > 0, Pi = projector on the space in (b):  integer matrices in the sectors of
      (patch symmetries that fix X) x (spin flip) of S_z = 0, then a floating Cholesky factorisation whose
      residual is computed and bounded together with its rounding error.
Exit code 0 and "VERIFY_A OK" if all three hold; exit code 1 otherwise.
"""
import itertools
import json
import math
import sys
import time
from fractions import Fraction

import numpy as np

START = time.time()
U = 2.0 ** -53
SHIFTS = [1e-3, 3e-4, 1e-4, 3e-5, 1e-5, 3e-6, 1e-6]


def fail(reason):
    print("VERIFY_A FAIL:", reason)
    sys.exit(1)


# ---------------------------------------------------------------- input
cert = json.load(open(sys.argv[1]))
ratio = Fraction(cert["ratio"])
DEN = int(cert["den"])
C0 = int(cert["identity"])
SITES = [tuple(p) for p in cert["patch"]]
INDEX = {p: i for i, p in enumerate(SITES)}
n = len(SITES)
TERMS = [([(tuple(e[:2]), tuple(e[2:])) for e in pairs], int(k)) for pairs, k in cert["terms"]]
if len(INDEX) != n or n % 2:
    fail("the patch must be a list of an even number of distinct sites")
for pairs, _ in TERMS:
    used = [p for e in pairs for p in e]
    if len(set(used)) != 2 * len(pairs) or not pairs or any(p not in INDEX for p in used):
        fail("a term is not a set of disjoint pairs of sites of the patch")
print(f"patch of {n} sites, ratio {ratio} = {float(ratio)}, {len(TERMS)} terms, denominator {DEN}")


def partner(p):
    """the other end of the dimer that contains the site p"""
    x, y = p
    return {(0, 0): (x + 1, y + 1), (1, 1): (x - 1, y - 1),
            (1, 0): (x + 1, y - 1), (0, 1): (x - 1, y + 1)}[(x % 2, y % 2)]


# ---------------------------------------------------------------- (a) lattice identity
MATRICES = [(1, 0, 0, 1), (-1, 0, 0, -1), (1, 0, 0, -1), (-1, 0, 0, 1),
            (0, 1, 1, 0), (0, -1, -1, 0), (0, 1, -1, 0), (0, -1, 1, 0)]


def affine(m, t):
    return lambda p: (m[0] * p[0] + m[1] * p[1] + t[0], m[2] * p[0] + m[3] * p[1] + t[1])


POINT_OPS = []  # one representative modulo (2Z)^2 of every lattice symmetry that maps dimers to dimers
for m in MATRICES:
    for t in itertools.product((0, 1), repeat=2):
        f = affine(m, t)
        if all(partner(f(p)) == f(partner(p)) for p in itertools.product((0, 1), repeat=2)):
            POINT_OPS.append((m, t))
if len(POINT_OPS) != 8 or len({m for m, _ in POINT_OPS}) != 8:
    fail("there should be 8 point operations")


def reduced(pairs):
    """class of a set of pairs modulo the translations (2Z)^2"""
    q = min(p for e in pairs for p in e)
    dx, dy = q[0] - q[0] % 2, q[1] - q[1] % 2
    return frozenset(frozenset((p[0] - dx, p[1] - dy) for p in e) for e in pairs)


total = {}
for m, t in POINT_OPS:
    f = affine(m, t)
    for pairs, k in TERMS:
        key = reduced([(f(a), f(b)) for a, b in pairs])
        total[key] = total.get(key, 0) + k
wanted = {}  # 4 sum_p h_p per cell; S_i.S_j = P_ij/2 - 1/4
for p in itertools.product((0, 1), repeat=2):
    wanted[reduced([(p, partner(p))])] = Fraction(2)
    for q in ((p[0] + 1, p[1]), (p[0], p[1] + 1)):
        wanted[reduced([(p, q)])] = 2 * ratio
if len(wanted) != 10:
    fail("a cell should have 2 dimers and 8 edges")
if any(Fraction(total.get(key, 0), DEN) != wanted.get(key, 0) for key in set(total) | set(wanted)):
    fail("(a) the images of X do not add up to 4 sum h_p")
if Fraction(8 * C0, DEN) != 4 * 2 * (Fraction(1, 2) - ratio):
    fail("(a) constant term")
print(f"(a) exact: {len(total)} classes of terms, all but the 10 Hamiltonian classes cancel")

# ---------------------------------------------------------------- (b) kernel
INNER = [(INDEX[p], INDEX[partner(p)]) for p in SITES if partner(p) in INDEX and p < partner(p)]
covered = {i for e in INNER for i in e}
OUTER = [i for i in range(n) if i not in covered]
MASKS = [([(INDEX[a], INDEX[b]) for a, b in pairs], k) for pairs, k in TERMS]


def swap_bits(pairs, q):
    for i, j in pairs:
        x = ((q >> i) ^ (q >> j)) & 1
        q = q ^ ((x << i) | (x << j))
    return q


for bits in itertools.product((0, 1), repeat=len(OUTER)):
    basis = np.array([sum(b << i for b, i in zip(bits, OUTER))], dtype=np.int64)
    sign = np.array([1], dtype=np.int64)
    for i, j in INNER:
        basis = np.concatenate([basis | 1 << i, basis | 1 << j])
        sign = np.concatenate([sign, -sign])
    image = {int(s): C0 * int(v) for s, v in zip(basis, sign)}
    for pairs, k in MASKS:
        for s, v in zip(swap_bits(pairs, basis).tolist(), sign.tolist()):
            image[s] = image.get(s, 0) + k * v
    if any(image.values()):
        fail("(b) X does not kill the singlets of the inner dimers")
print(f"(b) exact: X kills {len(INNER)} singlets x {2 ** len(OUTER)} states of {len(OUTER)} other sites")

# ---------------------------------------------------------------- (c) positivity
# The matrix is that of  2^d DEN (X + Pi),  d = number of inner dimers, 2^d Pi = prod (1 - P_dimer): integers.
d = len(INNER)
OPS = [([], C0 * 2 ** d)] + [(pairs, k * 2 ** d) for pairs, k in MASKS]
for size in range(d + 1):
    for subset in itertools.combinations(INNER, size):
        OPS.append((list(subset), (-1) ** size * DEN))
if sum(abs(k) for _, k in OPS) * 16 >= 2 ** 62:
    fail("integers too large for 64 bits")
canonical = {frozenset(frozenset(e) for e in pairs): k for pairs, k in MASKS}
GROUP = []  # permutations of the patch from lattice symmetries that fix the operator X (and hence Pi)
for m, t in POINT_OPS:
    for a, b in itertools.product(range(-12, 13), repeat=2):
        f = affine(m, (t[0] + 2 * a, t[1] + 2 * b))
        if all(f(p) in INDEX for p in SITES):
            g = [INDEX[f(p)] for p in SITES]
            if {frozenset(frozenset(g[i] for i in e) for e in key): k for key, k in canonical.items()} == canonical:
                GROUP.append(g)
if any([g[g[i]] for i in range(n)] != list(range(n)) for g in GROUP):
    GROUP = [list(range(n))]  # only groups of involutions are used; otherwise do not reduce


def permute(g, q):
    return sum(((q >> i) & 1) << j for i, j in enumerate(g))


states = np.array([q for q in range(1 << n) if bin(q).count("1") == n // 2], dtype=np.int64)
full = (1 << n) - 1
images = np.array([permute(g, states) for g in GROUP] + [full ^ permute(g, states) for g in GROUP])
where = np.full(1 << n, -1)
where[states] = np.arange(len(states))
rep = images.min(axis=0)
reps = np.unique(rep)
orbit = np.searchsorted(reps, rep)
size = np.bincount(orbit)
order = len(images)
# characters of the abelian group GROUP x {1, flip}: all sign functions that are homomorphisms
compose = [[GROUP.index([g[h[i]] for i in range(n)]) for h in GROUP] for g in GROUP]
characters = [c for c in itertools.product((1, -1), repeat=len(GROUP))
              if all(c[compose[i][j]] == c[i] * c[j] for i in range(len(GROUP)) for j in range(len(GROUP)))]
if len(characters) != len(GROUP):
    fail("number of characters")

dims = 0
lowest = math.inf
for chi in characters:
    for eps in (1, -1):
        value = np.array(list(chi) + [eps * c for c in chi], dtype=np.int64)
        # sign[t] = value of a group element that carries the representative of the orbit of t to t (0 if ambiguous)
        fixed = np.zeros(len(states), dtype=np.int64)
        for h in range(order):
            fixed += value[h] * (images[h] == rep)
        stab = order // size[orbit]
        good = np.abs(fixed) == stab
        sign = np.where(good, np.sign(fixed), 0)
        keep = np.nonzero(sign[where[reps]] == 1)[0]
        N = len(keep)
        if N == 0:
            continue
        dims += N
        col = np.full(len(reps), -1)
        col[keep] = np.arange(N)
        C = np.zeros((N, N), dtype=np.int64)
        rows = np.arange(N)
        for pairs, k in OPS:
            t = where[swap_bits(pairs, reps[keep])]
            c = col[orbit[t]]
            ok = c >= 0
            np.add.at(C, (rows[ok], c[ok]), k * sign[t[ok]])
        norm = size[keep]
        if not np.array_equal(C * norm[:, None], (C * norm[:, None]).T):
            fail("(c) the integer matrix is not symmetric")
        root = np.sqrt(norm.astype(float))
        A = C / float(DEN * 2 ** d) * root[:, None] / root[None, :]
        A = np.tril(A) + np.tril(A, -1).T
        entry = 8 * U * float(np.abs(A).sum(axis=1).max())  # rounding of the entries, as a bound on the norm
        found = None
        for s in SHIFTS:
            B = A.copy()
            B[rows, rows] -= s
            try:
                L = np.linalg.cholesky(B)
            except np.linalg.LinAlgError:
                continue
            # residual B - L L^T, computed and with the rounding error of the product added
            residual = float(np.linalg.norm(B - L @ L.T))
            error = 1.01 * residual + 1.01 * (N + 8) * U * (float((L * L).sum()) + float(np.linalg.norm(B))) + entry
            if np.any(np.triu(L, 1)):
                fail("(c) the factor is not triangular")
            if s > error:
                found = s - error
                break
        print(f"    sector {''.join('+' if v > 0 else '-' for v in list(chi) + [eps])}: dimension {N}, "
              + (f"X + Pi >= {found:.4e} (error bound {error:.1e})" if found else "not positive definite"), flush=True)
        if found is None:
            fail("(c) positivity")
        lowest = min(lowest, found)
if dims != len(states):
    fail("the sectors do not add up to S_z = 0")
print(f"VERIFY_A OK ratio {ratio} = {float(ratio)}, patch {n} sites, S_z=0 dimension {dims}, "
      f"X >= {math.floor(lowest * 1e7) / 1e7:.2e} (1 - Pi)")
print(f"time {time.time() - START:.0f} s", file=sys.stderr)
