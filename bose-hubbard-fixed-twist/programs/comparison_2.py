"""Theorem 2.2 and Remark 2.3, program 2, written separately from comparison_1.py.
log Tr_M exp(-beta K(U)) is convex in U, so its maximum over matrices of norm <= 1 sits at unitary matrices, and replacing each
U_b by the unitary part of the gradient never lowers it.  Every local maximum found in this way is compared with the value at U = 1.
 A: repulsion inside each species, different at each site, any function W of the total occupations.
 B: also u'_x n_1x n_2x with u'_x < u_x at every site (Remark 2.3(a)).
 C: u'_x > u_x at every site: lowest eigenvalue only (Remark 2.3(b)); for the trace the largest excess is printed (not proved).
Floating point; fixed seed; no part of the proof."""
import numpy as np
rng = np.random.default_rng(1)


def basis(m, M):
    return [(M,)] if m == 1 else [(k,) + r for k in range(M + 1) for r in basis(m - 1, M - k)]


def setup(n, bonds, M):                                       # mode (x,a) -> 2x+a
    B = basis(2 * n, M)
    I = {b: k for k, b in enumerate(B)}

    def hop(i, j):
        X = np.zeros((len(B), len(B)))
        for c, b in enumerate(B):
            if b[j] > 0:
                d = list(b)
                f = np.sqrt(d[j])
                d[j] -= 1
                d[i] += 1
                X[I[tuple(d)], c] = f * np.sqrt(d[i])
        return X
    return np.array(B, float), {(x, y, a, c): hop(2 * x + a, 2 * y + c) for x, y in bonds for a in (0, 1) for c in (0, 1)}


def log_trace(K, beta):
    e, v = np.linalg.eigh(K)
    w = np.exp(-beta * (e - e[0]))
    return -beta * e[0] + np.log(w.sum()), (v * (w / w.sum())) @ v.conj().T, e[0]


def run(kind, n, bonds, M, tries):
    N, H = setup(n, bonds, M)
    n1, n2 = N[:, 0::2], N[:, 1::2]
    t = n1 + n2
    excess, low, hit = -9., 9., 0
    for _ in range(tries):
        u = rng.choice([0, .3, 1, 4, 20, 200], n) * rng.uniform(.5, 1.5, n)
        J = rng.uniform(.2, 2, len(bonds))
        W = np.einsum('ij,jk,ik->i', t, rng.normal(size=(n, n)) * rng.choice([0, 1, 4]), t) + t @ (2 * rng.normal(size=n)) + np.cos(3 * t @ rng.normal(size=n)) * rng.choice([0, 2])
        D = W + (n1 * (n1 - 1) + n2 * (n2 - 1)) @ u / 2
        if kind == 'B':
            D = D + (n1 * n2) @ (u - rng.uniform(0, 8, n))
        if kind == 'C':
            D = D + (n1 * n2) @ (u + rng.uniform(.1, 8, n))
        beta = rng.choice([.3, 1, 3, 10])

        def K(U):
            X = np.zeros((len(D), len(D)), complex)
            for i, (x, y) in enumerate(bonds):
                for a in (0, 1):
                    for c in (0, 1):
                        X -= J[i] * U[i][a, c] * H[x, y, a, c]
            return X + X.conj().T + np.diag(D)
        ref, _, e0 = log_trace(K([np.eye(2)] * len(bonds)), beta)
        U = [np.linalg.qr(rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2)))[0] for _ in bonds]
        old = -1e99
        for _ in range(60):
            val, R, e = log_trace(K(U), beta)
            excess, low = max(excess, val - ref), min(low, e - e0)
            assert val > old - 1e-8 * (1 + abs(val))          # the ascent never goes down
            if val - old < 1e-9 * (1 + abs(val)):
                break
            old = val
            for i, (x, y) in enumerate(bonds):
                g = np.array([[np.sum(R.T * H[x, y, a, c]) for c in (0, 1)] for a in (0, 1)])
                p, _, q = np.linalg.svd(g.conj())
                U[i] = p @ q
        hit += abs(val - ref) < 1e-5
    good = low > -1e-9 and (kind == 'C' or excess < 1e-8)
    print('%s: sites %d, bonds %d, particles %d, dimension %3d: %d of %d ascents end at the value of U = 1; log Z(U)-log Z(1) <= %.0e, E(U)-E(1) >= %.0e'
          % (kind, n, len(bonds), M, len(D), hit, tries, max(excess, 1e-9), min(low, -1e-9)), 'ok' if good else 'BAD', flush=True)
    return good


bond, tri, ring = [(0, 1)], [(0, 1), (1, 2), (2, 0)], [(0, 1), (1, 2), (2, 3), (3, 0)]
res = []
for kind in 'ABC':
    for M in (2, 3, 5):
        res.append(run(kind, 2, bond, M, 30))
    for M in (2, 3):
        res.append(run(kind, 3, tri, M, 25))
    res.append(run(kind, 4, ring, 3, 12))
print('RESULT PASS' if all(res) else 'RESULT FAIL')
