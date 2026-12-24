"""Theorem 2.4 (two states in two gauge fields), program 1: random pairs of states with order parameters of all sizes.
The states have at most q-1 particles per site.  The lowest value is computed with the same cut; it is not below the true one, so the
inequality that is tested is slightly stronger than the theorem.  Floating point; fixed seed."""
import numpy as np
rng = np.random.default_rng(3)


def field_ops(n, q):
    a = np.diag(np.sqrt(np.arange(1, q)), 1)
    out = []
    for x in range(n):
        m = np.eye(1)
        for y in range(n):
            m = np.kron(m, a if y == x else np.eye(q))
        out.append(m)
    return out


graphs = [(2, [(0, 1)], 6), (3, [(0, 1), (1, 2), (2, 0)], 4), (3, [(0, 1), (1, 2)], 4), (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2), (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], 2)]
ops = [field_ops(n, q) for n, _, q in graphs]
good = True
for g, (n, bonds, q) in enumerate(graphs):
    a = ops[g]
    N = [x.T @ x for x in a]
    low, ratio, D = 9., 0., a[0].shape[0]
    for case in range(400):
        u = np.zeros(n) if q == 2 else 1 + 10**rng.uniform(-.5, 1.5, n)
        mu = rng.normal(size=n) * rng.choice([0, 1]) + rng.normal()
        site = sum(u[x] / 2 * (N[x] @ N[x] - N[x]) - mu[x] * N[x] for x in range(n))

        def H(A):
            m = sum(np.exp(1j * A[b]) * a[x].T @ a[y] for b, (x, y) in enumerate(bonds))
            return site - m - m.conj().T
        E0 = np.linalg.eigvalsh(H(np.zeros(len(bonds))))[0]

        def state(A):                                         # ground state with a source, so that <a_x> is not zero
            j = rng.normal(size=n) + 1j * rng.normal(size=n) if case % 3 == 0 else rng.choice([.05, .3, 1, 3]) * np.exp(1j * rng.normal(size=n) * rng.choice([.1, 1]))
            s = sum(j[x] * a[x].T for x in range(n)) * rng.choice([.02, .2, 1])
            return np.linalg.eigh(H(A) - s - s.conj().T)[1][:, 0]
        A1, A2 = (rng.normal(size=len(bonds)) * rng.choice([0, .3, 2]) for _ in (1, 2))
        p1, p2 = state(A1), state(A2)
        ex = lambda p, m: np.vdot(p, m @ p)
        v, m = [ex(p1, x) for x in a], [ex(p2, x) for x in a]
        dens = [(ex(p1, x) + ex(p2, x)).real for x in N]
        left = (ex(p1, H(A1)) + ex(p2, H(A2))).real - 2 * E0
        right = sum(abs(v[x] * np.conj(m[y]) - np.exp(1j * (A1[b] + A2[b])) * v[y] * np.conj(m[x]))**2 / (dens[x] + dens[y]) for b, (x, y) in enumerate(bonds))
        low = min(low, left - right)
        ratio = max(ratio, right / left if left > 1e-9 else 0)
    ok = low > -1e-9
    good &= ok
    print('sites %d, bonds %d, at most %d per site, 400 pairs: left - right >= 0; largest right/left %.3f' % (n, len(bonds), q - 1, ratio), 'ok' if ok else 'BAD')
print('RESULT PASS' if good else 'RESULT FAIL')
