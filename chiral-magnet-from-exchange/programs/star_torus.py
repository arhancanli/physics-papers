"""Star-lattice model with spin and orbital on every site, H = sum J tau^a tau^a sigma.sigma (J = 1 on triangles, x between triangles).
1. One cell (6 sites): all 4096 levels from diagonalisation of the spin model against the Majorana formula with the parity rule.
2. Tori: number of flux-free sectors of each chirality whose vacuum is a physical state; spread of these energies; fermion gap.
3. Two vortices: near-zero modes of one flavour and the energy of a pair against the distance.
Controls that must fail: the parity rule with the opposite sign; x = 2 (beyond sqrt 3) must NOT give three states and must NOT give zero modes.
Floating point. No proof uses these numbers."""
import itertools, resource, sys
import numpy as np
bad = 0
def check(name, ok, *info):
    global bad; bad += not ok; print("ok  " if ok else "BAD ", name, *info, flush=True)
def memory():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (2**20 if sys.platform == "darwin" else 2**10)
    if m > 280: sys.exit("BAD: above 280 MB")
    return m
def lattice(L1, L2, x):
    """sites 6*cell + (0,1,2 up, 3,4,5 down); site a and a+3 have the outer bond of colour a. Returns bonds (j,k,colour,J), j->k in the sense 0->1->2->0 on triangles."""
    c = lambda a, b: 6 * ((a % L1) * L2 + b % L2)
    tri, out = [], []
    for a in range(L1):
        for b in range(L2):
            for s in (0, 3):
                for i in range(3): tri.append((c(a, b) + s + i, c(a, b) + s + (i + 1) % 3, (i + 2) % 3, 1.0))
            for i, (da, db) in enumerate(((0, 0), (1, 0), (0, 1))):
                out.append((c(a, b) + i, c(a + da, b + db) + 3 + i, i, x, a, b))
    return tri, out
def matrix(N, bonds, A_of):   # A_jk = -2 J u_jk ; A_of = values of A on the bonds
    A = np.zeros((N, N))
    for (j, k, *_), v in zip(bonds, A_of): A[j, k] += v; A[k, j] -= v
    return A
def pfsign(A):
    A = A.copy(); n = len(A); s = 1
    for k in range(0, n - 1, 2):
        p = k + 1 + int(np.argmax(abs(A[k, k + 1:])))
        if p != k + 1:
            A[[k + 1, p]] = A[[p, k + 1]]; A[:, [k + 1, p]] = A[:, [p, k + 1]]; s = -s
        q = A[k, k + 1]; s *= 1 if q > 0 else -1
        if k + 2 < n:
            t = A[k, k + 2:] / q; w = A[k + 2:, k + 1].copy()
            A[k + 2:, k + 2:] += np.outer(t, w) - np.outer(w, t)
    return s
def parity_sign(N, bonds):
    """sign and power of i that bring prod_j (-i c1 c2 c3 b1 b2 b3)_j to (prod c1)(prod c2)(prod c3) prod_bonds (b_j b_k)"""
    new = [6 * j + d for d in range(3) for j in range(N)]
    for j, k, al, *_ in bonds: new += [6 * j + 3 + al, 6 * k + 3 + al]
    assert sorted(new) == list(range(6 * N))
    seen, s = [False] * len(new), 1
    for i in range(len(new)):
        n = 0
        while not seen[i]: seen[i] = True; i = new[i]; n += 1
        if n and n % 2 == 0: s = -s
    return s
def vacuum_physical(N, bonds, A, s0):
    """value (+1 or -1) of prod_j D_j in the vacuum of H = (i/4) sum_flavours sum A_jk c_j c_k"""
    z = (-1j) ** N * s0 * (pfsign(A) * 1j ** (N // 2)) ** 3
    for j, k, al, J, *_ in bonds: z *= -1j * np.sign(-A[j, k] / J)     # b_j b_k = -i u_jk, u = -A/(2J)
    assert abs(z.imag) < 1e-9 and abs(abs(z) - 1) < 1e-9
    return int(round(z.real))
# ---------------------------------------------------------------- 1. one cell
def spin_model_levels(bonds, n):
    X, Y, Z = np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])
    def two(M, j, k):
        o = np.ones((1, 1))
        for i in range(n): o = np.kron(o, M if i in (j, k) else np.eye(2))
        return o.real if M is not Y else np.real(o)
    T = {}
    for j, k, al, J, *_ in bonds: T[j, k] = J * two((X, Y, Z)[al], j, k)
    lev = []
    for up in range(n + 1):
        st = [sum(1 << i for i in c) for c in itertools.combinations(range(n), up)]; ix = {s: i for i, s in enumerate(st)}
        H = np.zeros((len(st) * 2**n,) * 2)
        for (j, k), t in T.items():
            W = -np.eye(len(st))
            for s in st:
                bj, bk = s >> j & 1, s >> k & 1
                W[ix[s ^ ((bj ^ bk) << j) ^ ((bj ^ bk) << k)], ix[s]] += 2   # sigma.sigma = 2 swap - 1
            H += np.kron(W, t)
        lev.append(np.linalg.eigvalsh(H)); del H
    return np.sort(np.concatenate(lev))
for x in (1.0, 0.6):
    tri, out = lattice(1, 1, x); B = tri + out; s0 = parity_sign(6, B)
    lev = spin_model_levels(B, 6); maj, wrong = [], []
    for u in itertools.product((1, -1), repeat=9):
        A = matrix(6, B, [-2 * b[3] * v for b, v in zip(B, u)]); e = np.linalg.eigvalsh(1j * A)[3:]
        q = None
        try: q = vacuum_physical(6, B, A + 0.0, s0)
        except (AssertionError, ZeroDivisionError, FloatingPointError): pass
        if abs(e).min() < 1e-9:    # a zero mode: both parities give the same energies
            q = 1
        E = np.array([-1.5 * e.sum() + sum(e[i % 3] for i in range(9) if m >> i & 1) for m in range(512)])
        odd = np.array([bin(m).count("1") & 1 for m in range(512)])
        maj.append(E[odd == (0 if q == 1 else 1)]); wrong.append(E[odd == (1 if q == 1 else 0)])
    M = np.sort(np.concatenate(maj))[16::32]; W = np.sort(np.concatenate(wrong))[16::32]
    check(f"one cell, x={x}: 4096 levels of the spin model = Majorana formula", abs(M - lev).max() < 1e-8, "max difference %.1e" % abs(M - lev).max())
    check("   control: opposite parity rule disagrees", abs(W - lev).max() > 1e-2, "max difference %.2f" % abs(W - lev).max())
memory()
# ---------------------------------------------------------------- 2. tori
def sector(L1, L2, x, chi, h1, h2, flips=()):
    tri, out = lattice(L1, L2, x)
    v = [2.0 * chi * b[3] for b in tri]
    for b in out:
        s = 1
        if b[2] == 1 and b[4] == L1 - 1: s *= h1
        if b[2] == 2 and b[5] == L2 - 1: s *= h2
        if (b[2], b[4], b[5]) in flips: s = -s
        v.append(2.0 * x * s)
    return tri + out, matrix(6 * L1 * L2, tri + out, v)
for x, want in ((1.0, 3), (0.5, 3), (1.6, 3), (2.0, 4)):
    good, rows = True, []
    for L1, L2 in ((2, 2), (2, 3), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5), (5, 6), (6, 6)):
        for chi in (1, -1):
            n, E, g = 0, [], 9
            for h1, h2 in itertools.product((1, -1), repeat=2):
                B, A = sector(L1, L2, x, chi, h1, h2)
                if chi == 1 and h1 == h2 == 1: s0 = parity_sign(len(A), B)
                e = np.linalg.eigvalsh(1j * A); e = e[e > 0]; g = min(g, e.min())
                if vacuum_physical(len(A), B, A, s0) == 1: n += 1; E.append(-1.5 * e.sum())
            good &= n == want
            if chi == 1: rows.append("%dx%d: %d, spread %.1e, fermion gap %.3f" % (L1, L2, n, max(E) - min(E), g))
    name = f"x={x}: physical vacua per chirality = {want} on ten tori, even and odd, both chiralities"
    check(name + (" (control: NOT three, this phase is not ours)" if want == 4 else ""), good); print("      " + "\n      ".join(rows[2::3]))
memory()
# ---------------------------------------------------------------- 3. two vortices
def pair(L, x, d):
    """flips of the outer bonds of colour 2 crossed by a straight string: vortices at its two ends, distance d"""
    return sector(L, L, x, 1, 1, 1, {(2, a, 3) for a in range(d)})
def vortices(L, flips):
    """plaquettes with flux -1, from the six outer bonds around each of them (chirality + everywhere)"""
    f = lambda c, a, b: -1 if (c, a % L, b % L) in flips else 1
    return [(a, b) for a in range(L) for b in range(L) if f(0, a, b) * f(1, a - 1, b) * f(2, a - 1, b) * f(0, a - 1, b + 1) * f(1, a - 1, b + 1) * f(2, a, b) == -1]
L = 11
check("strings of flipped bonds: vortices exactly at the two ends", all(vortices(L, {(2, a, 3) for a in range(d)}) == [(0, 3), (d, 3)] for d in range(1, 6)))
for x, zero in ((0.7, True), (1.3, True), (2.0, False)):
    e0 = np.linalg.eigvalsh(1j * sector(L, L, x, 1, 1, 1)[1]); E0 = -1.5 * e0[e0 > 0].sum(); r = []
    for d in range(1, 6):
        e = np.linalg.eigvalsh(1j * pair(L, x, d)[1]); p = np.sort(abs(e))
        r.append((d, p[1], p[2], -1.5 * e[e > 0].sum() - E0))
    txt = "; ".join("d=%d: |e|=%.4f, next %.3f, cost %.3f" % t for t in r)
    if zero: check(f"x={x}: one pair of near-zero modes per flavour for two distant vortices, bounded cost", r[-1][1] < 0.05 and r[-1][2] > 0.3 and max(t[3] for t in r) < 2 and min(t[3] for t in r) > 0, "\n      " + txt)
    else: check(f"x={x}: control, NO near-zero mode", r[-1][1] > 0.1, "\n      " + txt)
print("peak MB %.0f" % memory()); print("ALL PASSED" if not bad else "SOME BAD"); sys.exit(bad > 0)
