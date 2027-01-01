"""Hard-core bosons on small graphs, exact energies (floating point).
part 1: convexity of E(N) and gap at fixed N >= half of the charge gap, random graphs, |V| <= 2t (control V = 6t)
part 2: covariance bound behind the gap theorem, kernel of exp(-sH) on random graphs (control V = 6t)
part 3: ring of M sites with hops 1 and 3: charge gap against M, with two controls that keep a gap
usage: python3 gap_test.py [seed]"""
import sys, resource
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh, LinearOperator
from math import pi, cos

def sector(M, N):
    s = np.arange(1 << M, dtype=np.int64)
    c = np.zeros(1 << M, dtype=np.int8)
    for j in range(M): c += ((s >> j) & 1).astype(np.int8)
    return s[c == N]

def ham(M, N, bonds, eps=None):
    """bonds: list of (x, y, t, V)"""
    st = sector(M, N); n = len(st); diag = np.zeros(n); R = []; C = []; W = []
    for x, y, t, V in bonds:
        a = (st >> x) & 1; b = (st >> y) & 1
        diag += V * a * b
        i = np.nonzero(a != b)[0]
        j = np.searchsorted(st, st[i] ^ ((1 << x) | (1 << y)))
        R.append(i); C.append(j); W.append(np.full(len(i), -t))
    if eps is not None:
        for x in range(M): diag += eps[x] * ((st >> x) & 1)
    R.append(np.arange(n)); C.append(np.arange(n)); W.append(diag)
    return sp.csr_matrix((np.concatenate(W), (np.concatenate(R), np.concatenate(C))), shape=(n, n))

def big(M, N, bonds):
    """the same operator without stored matrix (less memory)"""
    st = sector(M, N); diag = np.zeros(len(st)); P = []
    for x, y, t, V in bonds:
        a = (st >> x) & 1; b = (st >> y) & 1; diag += V * a * b
        i = np.nonzero(a > b)[0]; P.append((t, i.astype(np.int32), np.searchsorted(st, st[i] ^ ((1 << x) | (1 << y))).astype(np.int32)))
    def mv(v):
        v = v.ravel(); u = diag * v
        for t, i, j in P: u[i] -= t * v[j]; u[j] -= t * v[i]
        return u
    return LinearOperator((len(st),) * 2, matvec=mv, dtype=float)

def levels(M, N, bonds, eps=None, k=2):
    if M > 12:
        H = big(M, N, bonds); n = H.shape[0]
        return np.sort(eigsh(H, k=k, which="SA", v0=np.ones(n) + 0.1 * np.cos(np.arange(n)), tol=1e-10, ncv=12)[0])
    H = ham(M, N, bonds, eps)
    if H.shape[0] <= 300: return np.linalg.eigvalsh(H.toarray())[:k]
    v0 = np.ones(H.shape[0]) + 0.1 * np.cos(np.arange(H.shape[0]))
    return np.sort(eigsh(H, k=k, which="SA", v0=v0, tol=1e-11)[0])

def random_graph(rng, M, vmax):
    b = {}
    p = rng.permutation(M)
    for i in range(1, M): b[tuple(sorted((int(p[i]), int(p[rng.integers(i)]))))] = 1
    for x in range(M):
        for y in range(x + 1, M):
            if rng.random() < .35: b[(x, y)] = 1
    out = []
    for (x, y) in b:
        t = rng.random() + .05
        V = vmax * t * (rng.choice([-1, 1]) if rng.random() < .5 else 2 * rng.random() - 1)
        out.append((x, y, t, V))
    return out

def part1(rng, vmax, count):
    worst = 9.; conv = 9.
    for _ in range(count):
        M = int(rng.integers(3, 8)); b = random_graph(rng, M, vmax); eps = rng.normal(size=M) * rng.choice([0, 1, 3])
        E = [levels(M, N, b, eps) for N in range(M + 1)]
        for N in range(1, M):
            D = E[N + 1][0] + E[N - 1][0] - 2 * E[N][0]; g = E[N][1] - E[N][0]
            conv = min(conv, D)
            if D > 1e-7: worst = min(worst, g / D)
    return worst, conv

def part2(rng, vmax, count):
    worst = -9.
    for _ in range(count):
        M = int(rng.integers(2, 6)); b = random_graph(rng, M, vmax); eps = rng.normal(size=M); s = rng.random() * 3
        Z = 0; cov = 0; ef = eg = q1 = q2 = 0
        for N in range(M + 1):
            w, U = np.linalg.eigh(ham(M, N, b, eps).toarray()); K = (U * np.exp(-s * w)) @ U.T
            st = sector(M, N)
            # functions of the bits with single-bit change at most 1: random signs times bits
            if N == 0: a = rng.choice([-1., 1.], size=M); c = rng.choice([-1., 1.], size=M)
            f = sum(a[x] * ((st >> x) & 1) for x in range(M)) * np.ones(len(st)); g = sum(c[x] * ((st >> x) & 1) for x in range(M)) * np.ones(len(st))
            z = K.sum(); Z += z; cov += f @ K @ g; ef += f @ K.sum(1); eg += K.sum(0) @ g; q1 += N * z; q2 += N * N * z
        cv = cov / Z - ef * eg / Z / Z; var = q2 / Z - (q1 / Z) ** 2
        worst = max(worst, abs(cv) - var)
    return worst

def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    rng = np.random.default_rng(seed); ok = True
    w, c = part1(rng, 2., 250)
    good = w >= .5 - 1e-8 and c >= -1e-8; ok &= good
    print(f"part 1, |V| <= 2t: smallest (gap at fixed N)/(charge gap) = {w:.6f} (theorem: >= .5), smallest charge gap = {c:.2e}  {'pass' if good else 'FAIL'}")
    w6, _ = part1(rng, 6., 250); good = w6 < .5; ok &= good
    print(f"  control, |V| <= 6t: smallest quotient = {w6:.6f}  {'fails as it must' if good else 'CONTROL DID NOT FAIL'}")
    a = part2(rng, 2., 300); good = a <= 1e-9; ok &= good
    print(f"part 2, |V| <= 2t: largest |cov| - Var(number) = {a:.2e} (theorem: <= 0)  {'pass' if good else 'FAIL'}")
    a = part2(rng, 6., 300); good = a > 1e-4; ok &= good
    print(f"  control, |V| <= 6t: {a:.2e}  {'fails as it must' if good else 'CONTROL DID NOT FAIL'}")
    print("part 3, charge gap Delta(N) in units of t; ring of M sites, hops 1 and 3")
    print("  column A: V = 2t, N = M/4;  B: V = 2t, N = M/2;  C: hop 1 only, hoppings 1 and 1/2 in turn (two sites per cell), V = 0, N = M/2;  D: V = 6t, N = M/2")
    Ms = [8, 12, 16, 20]; tab = []
    for M in Ms:
        ring = lambda V: [(j, (j + h) % M, 1., V) for h in (1, 3) for j in range(M)]
        alt = [(j, (j + 1) % M, 1. if j % 2 == 0 else .5, 0.) for j in range(M)]
        def D(b, N):
            e = [levels(M, n, b, k=1)[0] for n in (N - 1, N, N + 1)]
            return e[0] + e[2] - 2 * e[1]
        row = [D(ring(2.), M // 4), D(ring(2.), M // 2), D(alt, M // 2), D(ring(6.), M // 2)]
        tab.append(row); print(f"  M = {M:2d}   A {row[0]:7.4f}   B {row[1]:7.4f}   C {row[2]:7.4f}   D {row[3]:7.4f}   M*A {M*row[0]:7.3f}   M*B {M*row[1]:7.3f}", flush=True)
    T = np.array(tab)
    good = (np.diff(T[:, 0]) < 0).all() and (np.diff(T[:, 1]) < 0).all() and abs(T[-1, 2] - 1) < .12 and T[-1, 3] > 2
    ok &= good
    print("  C tends to 2|t - t'| = 1 (free fermions); an illustration, not a proof of anything")
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1e6 if sys.platform == "darwin" else 1e3)
    print(f"peak memory {m:.0f} MB"); print("PASS" if ok else "FAILED"); sys.exit(0 if ok else 1)
main()
