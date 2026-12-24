"""Proposition 2.5, program 2, written separately from counter_1.py: exact fractions, blocks of fixed particle number, own trial vectors
(rounded floating-point eigenvectors).  For part (c): complete bipartite graphs K_{m,m}, V = 5/2, mu' = 1, through the total spins of the two sides
(tridiagonal matrices; exact Sturm sequences, which need only the squares of the off-diagonal elements), and the minimum of f for some V."""
from fractions import Fraction as F
import numpy as np


def ham(n, hops, V, mu):
    N = 1 << n
    M = [[F(0)] * N for _ in range(N)]
    for s in range(N):
        M[s][s] = sum((v for (i, j), v in V.items() if s >> i & 1 and s >> j & 1), F(0)) - sum((mu[i] for i in range(n) if s >> i & 1), F(0))
        for (i, j), t in hops.items():
            if (s >> i & 1) != (s >> j & 1):
                M[s ^ (1 << i) ^ (1 << j)][s] -= t
    return M


def posdef(M, c):                                             # M + c > 0, block by block
    for k in range(len(M).bit_length()):
        idx = [s for s in range(len(M)) if bin(s).count('1') == k]
        A = [[M[a][b] + (c if a == b else 0) for b in idx] for a in idx]
        for i in range(len(A)):
            if A[i][i] <= 0:
                return False
            for r in range(i + 1, len(A)):
                if A[r][i] != 0:
                    f = A[r][i] / A[i][i]
                    for q in range(i, len(A)):
                        A[r][q] -= f * A[i][q]
    return True


def quotient(M, den=10**4):
    v = np.linalg.eigh(np.array(M, float))[1][:, 0]
    x = {i: F(int(round(a * den)), den) for i, a in enumerate(v) if round(a * den)}
    return sum(x[i] * x[j] * M[i][j] for i in x for j in x if M[i][j] != 0) / sum(a * a for a in x.values())


res = []


def say(name, value):
    res.append(bool(value))
    print(name, 'ok' if value else 'BAD', flush=True)


t = [F(1), F(2), F(2)]
mu = [F(5), F(1), F(2), F(2)]
H = ham(4, {(0, i + 1): t[i] for i in range(3)}, {(0, i + 1): 2 * t[i] for i in range(3)}, mu)
h = {(0, 5): t[0], (4, 1): t[0]}
for i in (2, 3):
    h[0, i] = h[4, 4 + i] = t[i - 1]
K = ham(8, h, {(a, a + i): 2 * t[i - 1] for a in (0, 4) for i in (1, 2, 3)}, mu + mu)
e = quotient(K)
say('star: one copy > -683/100: %s; two copies %.6f < -1387/100:' % (posdef(H, F(683, 100)), e), posdef(H, F(683, 100)) and e < F(-1387, 100))
del K
b = {(i, 3 + j): F(1) for i in range(3) for j in range(3)}
H = ham(6, b, {k: F(10) for k in b}, [F(1)] * 6)
e = quotient(ham(6, b, {}, [F(1)] * 6))                       # species 1 on one side, species 2 on the other: no repulsion acts
say('K33, V = 10, mu = 1: one copy > -401/100: %s; two copies %.6f < -889/100:' % (posdef(H, F(401, 100)), e), posdef(H, F(401, 100)) and e < F(-889, 100))


# K_{m,m}: states |i,k> with i, k particles on the two sides; hopping element -[(i+1)(m-i) k(m-k+1)]^{1/2} between (i,k) and (i+1,k-1)
def block(m, M, V, mu):
    r = range(max(0, M - m), min(m, M) + 1)
    return [V * i * (M - i) - mu * M for i in r], [F((i + 1) * (m - i) * (M - i) * (m - M + i + 1)) for i in list(r)[:-1]]


def above(m, V, mu, q):                                       # is the lowest eigenvalue > q? (all pivots of the tridiagonal blocks positive)
    for M in range(2 * m + 1):
        d, o = block(m, M, V, mu)
        p = None
        for k, a in enumerate(d):
            p = a - q - (o[k - 1] / p if k else 0)
            if p <= 0:
                return False
    return True


V, mp, found = F(5, 2), F(1), None
for m in range(2, 40):
    top = float(min(np.linalg.eigvalsh(np.diag([float(x) for x in d]) - np.diag(np.sqrt([float(x) for x in o]), 1) - np.diag(np.sqrt([float(x) for x in o]), -1))[0]
                    for d, o in (block(m, M, F(0), m * mp / 2) for M in range(2 * m + 1))))
    q = F(int(np.ceil(top * 1000)) + 1, 1000)                  # q is above the lowest value without repulsion
    if above(m, V, m * mp / 2, q / 2):                         # one copy with repulsion > q/2
        found = (m, q, not above(m, F(0), m * mp / 2, q))      # the exact Sturm count confirms an eigenvalue <= q
        break
say('K_{m,m}, V = 5/2, mu = m/2: a violation for m = %d: two copies have an eigenvalue <= %s, and twice one copy is larger:' % found[:2], found[2] and found[0] == 13)
grid = np.linspace(0, 1, 801)
a, c = np.meshgrid(grid, grid)
for V in (2.05, 2.5, 4., 10.):
    mp = V - np.sqrt(V * V - 4)
    f = (-2 * np.sqrt(a * (1 - a) * c * (1 - c)) + V * a * c - mp / 2 * (a + c)).min()
    sep = (-2 * grid * (1 - grid) - mp * grid).min()
    say("V = %5.2f, mu' = %.4f: min f = -mu'/2; per bond 2 min f = %.5f, separated species %.5f = -(2+mu')^2/8, smaller:" % (V, mp, 2 * f, sep),
        abs(f + mp / 2) < 1e-12 and abs(sep + (2 + mp)**2 / 8) < 1e-5 and sep < 2 * f)
print('RESULT PASS' if all(res) else 'RESULT FAIL')
