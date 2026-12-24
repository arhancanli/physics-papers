"""Theorem 2.2 (two copies with matrices of norm <= 1 on the bonds), program 1.
 Part 1: random cases in the space with M particles: lowest eigenvalues and traces of exp(-beta K) against U = 1.
 Part 2: single words of the expansion: |Theta_w(U)| <= Theta_w(1).
 Part 3: a word computed by joining strands into closed loops (Section 3) agrees with its trace in the occupation basis.
Floating point; fixed seed; no part of the proof."""
import itertools
from math import factorial
import numpy as np
rng = np.random.default_rng(20261224)
S2 = np.array([[0, 1], [1, 0]], complex)


def basis(m, n):
    return [(n,)] if m == 1 else [(k,) + r for k in range(n + 1) for r in basis(m - 1, n - k)]


def contraction(kind):
    z = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
    u, _, w = np.linalg.svd(z)
    if kind == 0:
        return u @ w
    if kind == 1:
        return u @ np.diag(rng.random(2)) @ w
    if kind == 2:
        return S2 * np.exp(2j * np.pi * rng.random())
    a = rng.random() * np.pi
    return np.array([[np.cos(a), np.sin(a)], [-np.sin(a), np.cos(a)]])


class Fock:                                                   # mode (species a, site x) -> a*n+x
    def __init__(self, n, M, bonds):
        self.S = basis(2 * n, M)
        self.ix = {c: i for i, c in enumerate(self.S)}
        o = np.array(self.S, float)
        self.n1, self.n2, self.t = o[:, :n], o[:, n:], o[:, :n] + o[:, n:]
        self.h = [[self.move(a * n + x, c * n + y) for a in (0, 1) for c in (0, 1)] for x, y in bonds]

    def move(self, i, j):                                     # a_i^* a_j
        m = np.zeros((len(self.S),) * 2)
        for k, c in enumerate(self.S):
            if c[j]:
                r = list(c)
                f = r[j]
                r[j] -= 1
                r[i] += 1
                m[self.ix[tuple(r)], k] = np.sqrt(f * r[i])
        return m


graphs = [(2, [(0, 1)], 6), (3, [(0, 1), (1, 2)], 4), (3, [(0, 1), (1, 2), (0, 2)], 4), (4, [(0, 1), (1, 2), (2, 3), (0, 3)], 3), (4, [(0, 1), (0, 2), (0, 3)], 3)]
cache = {}
dE, dZ, words = [], [], []
for case in range(1200):
    g = case % len(graphs)
    n, bonds, mmax = graphs[g]
    M = int(rng.integers(2, mmax + 1))
    if (g, M) not in cache:
        cache[g, M] = Fock(n, M, bonds)
    X = cache[g, M]
    hops = lambda U: [sum(U[b][a, c] * X.h[b][2 * a + c] for a in (0, 1) for c in (0, 1)) for b in range(len(bonds))]
    U = [contraction(int(rng.integers(4))) for _ in bonds]
    one = [np.eye(2)] * len(bonds)
    u = 10**rng.uniform(-1, 2, size=n)
    q = rng.normal(size=(n, n)) * rng.choice([0, 1])          # W: a random quadratic function of the total occupations
    diag = (X.n1 * (X.n1 - 1) + X.n2 * (X.n2 - 1)) @ u / 2 - X.t @ (2 * rng.normal(size=n)) + np.einsum('ki,ij,kj->k', X.t, q, X.t)

    def K(V):
        m = np.diag(diag).astype(complex)
        for h in hops(V):
            m -= h + h.conj().T
        return m
    e, f = np.linalg.eigvalsh(K(U)), np.linalg.eigvalsh(K(one))
    dE.append(e[0] - f[0])
    beta = rng.choice([.3, 1, 3])
    dZ.append(1 - np.exp(-beta * (e - f[0])).sum() / np.exp(-beta * (f - f[0])).sum())
    P = [np.diag(X.n1[:, x] * X.n2[:, x]) for x in range(n)]
    hU, h1 = hops(U), hops(one)
    for _ in range(3):
        pr = np.diag((X.t == X.t[rng.integers(len(X.S))]).all(1).astype(float))
        A, C = pr.astype(complex), pr.copy()
        steps = [(int(rng.integers(len(bonds))), rng.random() < .5) for _ in range(int(rng.integers(1, 6)))]
        steps += [(steps[i][0], not steps[i][1]) for i in rng.permutation(len(steps))]       # the occupations return to the initial ones
        for b, d in steps:
            if rng.random() < .4:
                x = int(rng.integers(n))
                A, C = P[x] @ A, P[x] @ C
            A, C = (hU[b].conj().T if d else hU[b]) @ A, (h1[b].T if d else h1[b]) @ C
        words.append((np.trace(pr @ C) - abs(np.trace(pr @ A)), np.trace(pr @ C)))
words = np.array(words)
nz = int((words[:, 1] > 1e-9).sum())
good1 = min(dE) > -1e-9 and min(dZ) > -1e-9
print('part 1: cases %d, smallest E(U)-E(1) = %.0e, smallest 1-Z(U)/Z(1) = %.0e' % (len(dE), min(min(dE), 0) or 0, min(min(dZ), 0) or 0), 'ok' if good1 else 'BAD')
good2 = (words[:, 0] > -1e-8 * (1 + words[:, 1])).all() and nz > 300
print('part 2: words %d, with non-zero trace at U = 1: %d, all |word(U)| <= word(1):' % (len(words), nz), 'ok' if good2 else 'BAD')


def strands(word, occ):                                       # Leibniz' rule: all choices of labels; yields the open ends at the top and the links
    def rec(k, tops, links, cnt):
        if k == len(word):
            yield tops, links
            return
        op = word[k]
        if op[0] == 'h':                                      # a_x^* U a_y
            _, x, y, U = op
            for j in range(len(tops[y])):
                t = {z: list(v) for z, v in tops.items()}
                e = t[y].pop(j)
                t[x].append(('n', cnt))
                yield from rec(k + 1, t, links + [(('n', cnt), e, U)], cnt + 1)
        else:                                                 # P_x^* P_x
            x = op[1]
            for i, j in itertools.combinations(range(len(tops[x])), 2):
                t = {z: list(v) for z, v in tops.items()}
                e2, e1 = t[x].pop(j), t[x].pop(i)
                a, b = ('n', cnt), ('n', cnt + 1)
                t[x] += [a, b]
                yield from rec(k + 1, t, links + [(e1, e2, S2), (a, b, S2 / 2)], cnt + 2)
    yield from rec(0, {x: [('i', x, k) for k in range(o)] for x, o in enumerate(occ)}, [], 0)


def loops(links):                                             # product of the traces of all closed loops
    at = {}
    for l, (p, q, _) in enumerate(links):
        at.setdefault(p, []).append(l)
        at.setdefault(q, []).append(l)
    used, val = set(), 1.
    for l0, (start, cur, A) in enumerate(links):
        if l0 in used:
            continue
        used.add(l0)
        while cur != start:
            l = [k for k in at[cur] if k not in used][0]
            used.add(l)
            a, b, M = links[l]
            A, cur = (A @ M, b) if a == cur else (A @ M.T, a)
        val *= np.trace(A)
    return val


def by_loops(word, occ):
    tot = 0
    n = len(occ)
    for tops, links in strands(word, occ):
        for perm in itertools.product(*[itertools.permutations(range(o)) for o in occ]):
            tot += loops(links + [(('i', x, k), tops[x][perm[x][k]], np.eye(2, dtype=complex)) for x in range(n) for k in range(occ[x])])
    return tot / np.prod([factorial(o) for o in occ])


def by_trace(word, occ):
    n = len(occ)
    tot = 0
    for c0 in itertools.product(*[range(o + 1) for o in occ]):
        c0 = c0 + tuple(o - a for o, a in zip(occ, c0))
        st = {c0: 1. + 0j}
        for op in word:
            new = {}
            for c, am in st.items():
                if op[0] == 'h':
                    _, x, y, U = op
                    for a in (0, 1):
                        for b in (0, 1):
                            i, j = a * n + x, b * n + y
                            if c[j]:
                                r = list(c)
                                f = r[j]
                                r[j] -= 1
                                r[i] += 1
                                new[tuple(r)] = new.get(tuple(r), 0) + am * U[a, b] * np.sqrt(f * r[i])
                elif c[op[1]] * c[n + op[1]]:
                    new[c] = new.get(c, 0) + am * c[op[1]] * c[n + op[1]]
            st = new
        tot += st.get(c0, 0)
    return tot


err, gap, cnt, nz = 0, 9, 0, 0
while cnt < 1000:
    n = int(rng.integers(2, 4))
    occ = [int(a) for a in rng.integers(0, 3, size=n)]
    if not 1 <= sum(occ) <= 4:
        continue
    word, o, steps = [], list(occ), []
    for _ in range(int(rng.integers(1, 4))):
        if rng.random() < .4 and max(o) >= 2:
            word.append(('p', int(np.argmax(o))))
        y = int(rng.choice([y for y in range(n) if o[y]]))
        x = int(rng.choice([z for z in range(n) if z != y]))
        word.append(('h', x, y, contraction(int(rng.integers(2)))))
        o[x] += 1
        o[y] -= 1
        steps.append((x, y))
    if rng.random() < .5 and max(o) >= 2:
        word.append(('p', int(np.argmax(o))))
    word += [('h', steps[i][1], steps[i][0], contraction(int(rng.integers(2)))) for i in rng.permutation(len(steps))]
    w1 = [(op[0], op[1], op[2], np.eye(2)) if op[0] == 'h' else op for op in word]
    a, b, c = by_loops(word, occ), by_trace(word, occ), by_trace(w1, occ).real
    err = max(err, abs(a - b) / max(1, c))
    gap = min(gap, (c - abs(b)) / max(1, c))
    cnt += 1
    nz += c > 1e-9
good3 = err < 1e-11 and gap > -1e-11 and nz > 300
print('part 3: words %d, non-zero %d, loops against trace: difference below 1e-11, |word(U)| <= word(1):' % (cnt, nz), 'ok' if good3 else 'BAD')
print('RESULT PASS' if good1 and good2 and good3 else 'RESULT FAIL')
