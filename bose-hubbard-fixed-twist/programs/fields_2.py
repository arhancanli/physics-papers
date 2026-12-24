"""Theorem 2.4, program 2, written separately from fields_1.py: gradient ascent of right side / left side over all pairs of pure states
(at most q-1 particles per site) and all phases.  The lowest value E is computed with a larger cut Q.  Floating point; fixed seed."""
import numpy as np
from scipy.optimize import minimize
rng = np.random.default_rng(7)


def ops(n, q):
    a = np.diag(np.sqrt(np.arange(1, q)), 1)
    A = []
    for i in range(n):
        m = np.eye(1)
        for j in range(n):
            m = np.kron(m, a if i == j else np.eye(q))
        A.append(m)
    return A


def run(n, bonds, u, mu, q, Q, tries):
    def ham(A, th):
        X = np.zeros((A[0].shape[0],) * 2, complex)
        for (x, y), t in zip(bonds, th):
            h = np.exp(1j * t) * A[x].T @ A[y]
            X -= h + h.conj().T
        for z in A:
            m = np.diag(z.T @ z)
            X += np.diag(u / 2 * m * (m - 1) - mu * m)
        return X
    E0 = np.linalg.eigvalsh(ham(ops(n, Q), [0] * len(bonds)))[0]
    A = ops(n, q)
    d = q**n
    nn = [np.diag(z.T @ z) for z in A]

    def ratio(p):
        w = [p[0:d] + 1j * p[d:2 * d], p[2 * d:3 * d] + 1j * p[3 * d:4 * d]]
        w = [z / np.linalg.norm(z) for z in w]
        th = p[4 * d:].reshape(2, -1)
        left = sum(np.real(w[i].conj() @ ham(A, th[i]) @ w[i]) for i in (0, 1)) - 2 * E0
        c = [[np.vdot(w[i], z @ w[i]) for z in A] for i in (0, 1)]
        N = [sum(abs(w[i])**2 @ m for i in (0, 1)) for m in nn]
        right = sum(abs(c[0][x] * np.conj(c[1][y]) - np.exp(1j * (th[0][k] + th[1][k])) * c[0][y] * np.conj(c[1][x]))**2 / (N[x] + N[y]) for k, (x, y) in enumerate(bonds))
        return -right / left
    best = min(minimize(ratio, rng.normal(size=4 * d + 2 * len(bonds)), method='L-BFGS-B', options=dict(maxiter=60)).fun for _ in range(tries))
    print('sites %d, u = %g, mu = %g: largest right/left found by ascent %.2f (must be <= 1)' % (n, u, mu, -best), 'ok' if -best <= 1 else 'BAD', flush=True)
    return -best <= 1


res = [run(2, [(0, 1)], 1., .3, 4, 9, 5), run(2, [(0, 1)], 8., 1., 3, 8, 5), run(3, [(0, 1), (1, 2), (2, 0)], 6., 1., 2, 5, 3)]
print('RESULT PASS' if all(res) else 'RESULT FAIL')
