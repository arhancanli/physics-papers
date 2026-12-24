"""False variants of Theorems 2.2 and 2.4 on stored cases (controls.json): each must be refuted.  Nothing here is random."""
import json
import os
import numpy as np
data = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'controls.json')))
res = []


def say(name, value):
    res.append(bool(value))
    print('refuted:' if value else 'WRONG', name)


def basis(m, M):
    return [(M,)] if m == 1 else [(k,) + r for k in range(M + 1) for r in basis(m - 1, M - k)]


def two_sites(M):                                             # one bond, two species; mode (x,a) -> 2x+a
    B = basis(4, M)
    I = {b: k for k, b in enumerate(B)}
    H = {}
    for i in range(4):
        for j in range(4):
            X = np.zeros((len(B),) * 2)
            for c, b in enumerate(B):
                if b[j]:
                    d = list(b)
                    f = np.sqrt(d[j])
                    d[j] -= 1
                    d[i] += 1
                    X[I[tuple(d)], c] = f * np.sqrt(d[i])
            H[i, j] = X
    return np.array(B, float), H


def lowest(M, U, u, up, site, R=((0, 0), (0, 0))):
    N, H = two_sites(M)
    n1, n2 = N[:, 0::2], N[:, 1::2]
    X = sum(U[a][c] * H[a, 2 + c] for a in (0, 1) for c in (0, 1)) * (1 + 0j)
    D = (n1 * (n1 - 1) + n2 * (n2 - 1)) @ np.array(u) / 2. + (n1 * n2) @ np.array(up, float) + (n1 + n2) @ np.array(site, float)
    local = sum(R[a][c] * (H[a, c] + H[2 + a, 2 + c]) for a in (0, 1) for c in (0, 1))
    return np.linalg.eigvalsh(np.diag(D) - X - X.conj().T + local)[0]


one, s = [[1, 0], [0, 1]], [[0, 1], [1, 0]]
c = data['mixed_signs']
U = np.array([complex(*z) for z in c['U']]).reshape(2, 2)
assert np.linalg.norm(U, 2) < 1 + 1e-8
d = lowest(c['particles'], U, c['u'], c['u_prime'], c['site_energy']) - lowest(c['particles'], one, c['u'], c['u_prime'], c['site_energy'])
say("Remark 2.3(b) with u' > u at one site and u' < u at the other, 3 particles on 2 sites: E(U)-E(1) = %.3f" % d, d < -.1)
d = lowest(1, 1.1 * np.array(s), [0, 0], [0, 0], [0, 0]) - lowest(1, one, [0, 0], [0, 0], [0, 0])
say('Theorem 2.2 with matrices of norm 1.1: E(U)-E(1) = %.3f' % d, d < -.05)
d = lowest(1, one, [0, 0], [0, 0], [0, 0], s) - lowest(1, one, [0, 0], [0, 0], [0, 0])
say('Remark 2.3(a) with the matrix s on the sites, one particle: energy changes by %.3f' % d, d < -.5)
c = data['two_fields']


def ham(q, th):
    a = np.diag(np.sqrt(np.arange(1, q)), 1)
    a1, a2 = np.kron(a, np.eye(q)), np.kron(np.eye(q), a)
    h = np.exp(1j * th) * a1.T @ a2
    n = np.diag(np.kron(np.arange(q), np.ones(q))), np.diag(np.kron(np.ones(q), np.arange(q)))
    return a1, a2, n, sum(c['u'] / 2 * (m @ m - m) - c['mu'] * m for m in n) - h - h.conj().T


q, x = c['cut'], np.array(c['vector'])
E0 = np.linalg.eigvalsh(ham(c['lowest_value_cut'], 0)[3])[0]
w = [x[0:q * q] + 1j * x[q * q:2 * q * q], x[2 * q * q:3 * q * q] + 1j * x[3 * q * q:4 * q * q]]
w = [z / np.linalg.norm(z) for z in w]
th = x[4 * q * q:]
a1, a2, n, _ = ham(q, 0)
left = sum(np.vdot(z, ham(q, t)[3] @ z).real for z, t in zip(w, th)) - 2 * E0
v, m = ([np.vdot(z, a @ z) for a in (a1, a2)] for z in w)
Nb = sum(np.vdot(z, k @ z).real for z in w for k in n)
right = abs(v[0] * np.conj(m[1]) - np.exp(1j * th.sum()) * v[1] * np.conj(m[0]))**2 / Nb
say('Theorem 2.4 with 5 times the right side: right/left = %.3f' % (5 * right / left), 5 * right > left > 0)
print('RESULT CONTROLS REFUTED' if all(res) else 'RESULT FAIL')
