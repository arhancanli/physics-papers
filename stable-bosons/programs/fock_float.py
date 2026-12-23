# Program B. Occupation numbers, matrices built from Kronecker products, floating point; the counterexamples again in integers
# (characteristic polynomials by the Faddeev-LeVerrier recursion). Shares no code with words_exact.py.
# usage: fock_float.py            all tests; last line RESULT
#        fock_float.py control X  X = attraction | neighbour | signs | delta-above | delta-below ; prints REFUSED, exit 1
import sys
import numpy as np
from math import comb, factorial, sqrt, exp
rng = np.random.default_rng(20261224)

class Fock:
    """all states of V sites with at most `cap` particles per site, sorted into sectors of fixed N"""
    def __init__(s, V, cap):
        a = np.diag(np.sqrt(np.arange(1., cap + 1)), 1); one = np.eye(cap + 1); s.V = V; s.a = []
        for x in range(V):
            m = np.eye(1)
            for y in range(V): m = np.kron(m, a if y == x else one)
            s.a.append(m)
        s.n = [np.round(np.einsum('ij,ij->j', m, m)) for m in s.a]; s.tot = sum(s.n)
        lf = np.array([sqrt(factorial(k)) for k in range(cap + 1)]); s.chi = 1 / np.prod([lf[n.astype(int)] for n in s.n], axis=0)
        s.idx = {}
    def sec(s, N, hard=()):
        k = (N, tuple(hard))
        if k not in s.idx: s.idx[k] = np.flatnonzero((s.tot == N) & np.all([s.n[x] <= 1 for x in hard] or [s.tot >= 0], axis=0))
        return s.idx[k]
    def ham(s, N, t, v, U, W=None):                 # U[x] = inf allowed
        hard = [x for x in range(s.V) if np.isinf(U[x])]; i = s.sec(N, hard); g = np.ix_(i, range(len(s.tot))); H = np.zeros((len(i),) * 2)
        A = [m[:, i] for m in s.a]                   # a_x restricted to the sector
        for x in range(s.V):
            for y in range(s.V):
                if x != y and t[x, y]: H -= t[x, y] * (A[x].T @ A[y])
        d = sum(v[x] * s.n[x][i] for x in range(s.V)) + sum(U[x] * s.n[x][i] * (s.n[x][i] - 1) / 2 for x in range(s.V) if not np.isinf(U[x]))
        if W is not None: d = d + sum(W[x, y] * s.n[x][i] * s.n[y][i] for x in range(s.V) for y in range(x))
        return H + np.diag(d), i
F = {}
def fock(V, cap):
    if (V, cap) not in F: F[V, cap] = Fock(V, cap)
    return F[V, cap]

def system(V, kind=''):
    t = np.triu(10 ** rng.uniform(-1.5, .7, (V, V)) * (rng.random((V, V)) < .75), 1)
    if kind == 'signs': t = -np.triu(10 ** rng.uniform(-.15, .15, (V, V)), 1)      # frustrated: all products over triangles < 0
    t = t + t.T; v = rng.normal(size=V) * rng.choice([0, 1, 5]); U = 10 ** rng.uniform(-2, 2, V)
    if kind == 'signs': v *= 0; U = np.full(V, 10 ** rng.uniform(.3, 1.5))
    if kind == '' and rng.random() < .3: U[rng.random(V) < .5] = np.inf
    if kind == 'attraction': U = -10 ** rng.uniform(-2, .5, V)
    W = None
    if kind == 'neighbour': W = (t > 0) * 10 ** rng.uniform(0, 2)
    return t, v, U, W
def convex(kind='', cases=400):
    """finite-time inequality at three times and convexity of E; returns numbers of violations"""
    bt = be = lines = 0; worst = 9.; strict = 9.; zt = 0
    for _ in range(cases):
        V = int(rng.choice([2, 3, 4])); top = {2: 6, 3: 6, 4: 5}[V]; f = fock(V, top); t, v, U, W = system(V, kind); E = []; D = []; Z = []
        scale = np.abs(t).sum() + np.abs(v).sum() + np.abs(U[np.isfinite(U)]).sum() + 1; betas = (.3 / scale, 3 / scale, 1.)
        for N in range(top + 1):
            H, i = f.ham(N, t, v, U, W)
            if not len(i): E.append(np.inf); D.append([0.] * 3); Z.append([0.] * 3); continue
            w, X = np.linalg.eigh(H); c = (f.chi[i] @ X) ** 2; E.append(w[0]); D.append([(c * np.exp(-b * w)).sum() for b in betas] if N else [1.] * 3)
            Z.append([np.exp(-b * w).sum() for b in betas] if N else [1.] * 3)
        for N in range(1, top):
            if np.isinf(E[N + 1]): continue
            lines += 1; s = E[N + 1] + E[N - 1] - 2 * E[N]; be += s < -1e-9 * scale; worst = min(worst, s / scale)
            for b in range(3):
                bt += N * D[N][b] ** 2 < (N + 1) * D[N - 1][b] * D[N + 1][b] * (1 - 1e-9); zt += Z[N][b] ** 2 < Z[N - 1][b] * Z[N + 1][b] * (1 - 1e-9)
    return lines, bt, be, worst, zt

def onsite_convex(cases=4000):
    """no theorem here: a general convex function of n at each site (the same at all sites) in place of U n(n-1)/2"""
    bad = 0
    for _ in range(cases):
        V = int(rng.choice([2, 3])); f = fock(V, 6); t, v, _, _ = system(V); g = np.r_[0, 0, np.cumsum(np.sort(rng.choice([0, 0, 1], 5) * 10 ** rng.uniform(-2, 3, 5)))]; E = [0.]
        for N in range(1, 7): H, i = f.ham(N, t, v, np.zeros(V)); E.append(np.linalg.eigvalsh(H + np.diag(sum(g[f.n[x][i].astype(int)] for x in range(V))))[0])
        bad += np.diff(E, 2).min() < -1e-9 * (np.abs(t).sum() + np.abs(v).sum() + g[-1] + 1)
    return cases, bad

def spins(D_range, cases=200):
    """hard cores with neighbour coupling: H = -sum t(S+S- + h.c.) + 2 sum t Delta SzSz - sum h Sz, direct 2^n matrices"""
    bad = 0; low = 9.
    for c in range(cases):
        n = int(rng.integers(3, 7)); H = np.zeros((2 ** n,) * 2); sc = 0; st = np.arange(2 ** n); sz = [((st >> x) & 1) - .5 for x in range(n)]
        star = D_range[0] >= 1 and c % 2 == 0        # beyond +1 the violation is seen near stars
        for x in range(n):
            H[st, st] -= (0 if star else rng.normal()) * sz[x]
            for y in range(x):
                if (star and y > 0) or rng.random() > .7 and not star: continue
                t = 1. if star else 10 ** rng.uniform(-1, .5); D = rng.uniform(*D_range); sc += t
                H[st, st] += 2 * t * D * sz[x] * sz[y]; flip = st[(sz[x] > 0) != (sz[y] > 0)]; H[flip ^ (1 << x) ^ (1 << y), flip] -= t
        N = sum(((st >> x) & 1) for x in range(n)); E = [np.linalg.eigvalsh(H[np.ix_(N == k, N == k)])[0] for k in range(n + 1)]
        m = np.diff(E, 2).min() / (sc + 1); bad += m < -1e-10; low = min(low, m)
    return cases, bad, low

def groundstate(f, N, t, v, U):
    H, i = f.ham(N, t, v, U); w, X = np.linalg.eigh(H); p = np.zeros(len(f.tot)); p[i] = X[:, 0] * np.sign(X[:, 0].sum()); return p
def groups(k):                                      # difference tables of small abelian groups
    if k == 0: return 4, [[x ^ y for y in range(4)] for x in range(4)]
    return k, [[(x - y) % k for y in range(k)] for x in range(k)]
def pairs(cases=60):
    b1 = b2 = b3 = 0; r1 = 9.
    for c in range(cases):
        tor = c % 2; V, dif = groups(int(rng.choice([0, 3, 4])) if tor else 0); N = int(rng.integers(2, 6 if V < 4 else 5)); f = fock(V, 6 if V < 4 else 5); st = []
        for k in (N - 2, N):
            t, v, U, _ = system(V); U[np.isinf(U)] = 50.
            if tor: s = 10 ** rng.uniform(-1, 1, V); t = np.array([[s[dif[x][y]] + s[dif[y][x]] for y in range(V)] for x in range(V)]) * (1 - np.eye(V)); v = np.zeros(V); U = np.full(V, U[0])
            else: t = t + .01 * (1 - np.eye(V))
            st.append(groundstate(f, k, t, v, U))
        L, R = st; G = np.array([[L @ (f.a[x] @ (f.a[y] @ R)) for y in range(V)] for x in range(V)]); ev = np.linalg.eigvalsh(G); b1 += ev[-2] > 1e-10 or G.min() < -1e-12
        a0 = sum(f.a) / sqrt(V); q = a0 @ R; q2 = a0 @ q; b2 += q2 @ q2 > 2 * (1 - 1 / N) * (q @ q) ** 2 + 1e-10
        if tor: rho = q @ q / V; b3 += rho * sqrt(2 * (1 - 1 / N)) < G[0, 0] - 1e-10 or rho * 2 ** 1.5 < G.max() - 1e-10; r1 = min(r1, rho / G[0, 0])
    return cases, b1, b2, b3, r1

# --- the counterexamples in integers: characteristic polynomials and Descartes' rule, which is exact when all zeros are real
def charpoly(A):                                    # Faddeev-LeVerrier in Python integers; coefficients of det(x - A), highest first
    n = len(A); M = [[0] * n for _ in range(n)]; c = [1]
    for k in range(1, n + 1):
        M = [[sum(A[i][l] * M[l][j] for l in range(n) if A[i][l]) + (c[-1] * (i == j)) for j in range(n)] for i in range(n)]
        s = sum(sum(A[i][l] * M[l][i] for l in range(n) if A[i][l]) for i in range(n)); assert s % k == 0; c.append(-s // k)
    return c
def count_below(A, num, den):                       # Descartes: eigenvalues of den*A - num that are positive = sign changes; none may vanish
    B = [[den * A[i][j] - num * (i == j) for j in range(len(A))] for i in range(len(A))]; c = charpoly(B); assert c[-1] != 0
    c = [x for x in c if x]; return len(A) - sum((a > 0) != (b > 0) for a, b in zip(c, c[1:]))
def integer_ham(V, N, t, U, W, hard=False, v=None):  # not symmetric, integer entries, similar to H: action on monomials, written with lists
    S = [[]]
    for _ in range(V): S = [s + [k] for s in S for k in range(N + 1)]
    S = [s for s in S if sum(s) == N and not (hard and max(s) > 1)]; A = [[0] * len(S) for _ in S]
    for j, s in enumerate(S):
        A[j][j] += sum(U * k * (k - 1) // 2 for k in s) + sum(w * s[x] * s[y] for x, y, w in W) + (sum(p * q for p, q in zip(v, s)) if v else 0)
        for x, y, w in t:
            for p, q in ((x, y), (y, x)):
                r = s[:]; r[p] += 1; r[q] -= 1
                if r in S and s[q]: A[S.index(r)][j] -= w * s[q]
    return A
def integers():
    ok = True; leaf = [(0, 1), (0, 2), (0, 3)]; allb = [(x, y) for x in range(4) for y in range(x)]
    def E(N, t, U, W, hard=False, v=None): return lambda num, den: count_below(integer_ham(4, N, t, U, W, hard, v), num, den)
    # star, W = 14: E(1) < -1.732, E(3) < 1/1000, E(2) > -0.866 + 1/1000
    st = [(x, y, 1) for x, y in leaf]; w = [(x, y, 14) for x, y in leaf]
    for U, hard in ((0, False), (1, False), (20, False), (0, True)):
        r = E(1, st, U, w, hard)(-1732, 1000) >= 1 and E(3, st, U, w, hard)(1, 1000) >= 1 and E(2, st, U, w, hard)(-864, 1000) == 0; ok &= r
        print(f'star, W=14, U={"infinity" if hard else U}: E(1) < -1.732, E(3) < 0.001, E(2) >= -0.864:', r)
    # complete graph, hopping -1: E(2) <= -2 + 1/1000, E(4) < a, E(3) >= b with a - 2 + 1/1000 < 2b
    k4 = [(x, y, -1) for x, y in allb]
    for U, a, b in ((4, -2298, -2057), (20, -910, -1345)):
        r = E(2, k4, U, [])(-1999, 1000) >= 1 and E(3, k4, U, [])(b, 1000) == 0 and E(4, k4, U, [])(a, 1000) >= 1 and a - 1999 < 2 * b; ok &= r
        print(f'complete graph, hopping -1, U={U}: E(2) < -1.999, E(4) < {a / 1000}, E(3) >= {b / 1000}:', r)
    return ok

def table():
    def cond(V, N, t, v, U, top=False):
        f = fock(V, N); p = groundstate(f, N, t, v, np.full(V, float(U))); G = np.array([[p @ (f.a[x].T @ (f.a[y] @ p)) for y in range(V)] for x in range(V)]); return np.linalg.eigvalsh(G)[-1] if top else G.sum() / V
    d = .001; t = np.zeros((4, 4)); t[0, 1] = t[1, 0] = 1; t[2, 3] = t[3, 2] = .1; t[0, 2] = t[2, 0] = d; out = []
    for U in ('0.7', '0.85', '0.9', '1'): out.append(('dimers', U, cond(4, 5, t, t.sum(0), U) / 5))
    g = [0, -4.987475, 5.012475, 4.987525]; t = np.array([[g[x ^ y] for x in range(4)] for y in range(4)])
    for U in ('0.02', '0.05', '1'): out.append(('signs', U, cond(4, 3, t, np.zeros(4), U) / 3))
    t = np.array([[0, .02], [.02, 0]])
    for U in ('0.6', '1', '1.5'): out.append(('tilt', U, cond(2, 4, t, np.array([0., 1.]), U, True)))
    for U in ('0', '1', '2', '4'):                   # closed formula of the paper
        u = float(U); R = sqrt(u * u / 4 + 4); J = 8 / R * np.sinh(R) / (2 * np.cosh(R) + exp(-u / 2)); out.append(('warm', U, (2 + J) / 4))
    for n, U, x in out: print(f'TAB {n} U={U} {x:.6f}')
def twobosons():                                    # energy equation and condensate formula of the paper against diagonalisation
    worst = 0; mono = True
    for c in range(20):
        V, dif = groups([0, 3, 4][c % 3]); s = 10 ** rng.uniform(-1, 1, V); t = np.array([[s[dif[x][y]] + s[dif[y][x]] for y in range(V)] for x in range(V)]) * (1 - np.eye(V)); f = fock(V, 6 if V < 4 else 5); last = 2.
        e = np.sort(2 * (t.sum(0)[0] - np.linalg.eigvalsh(t)))[1:]
        for U in np.sort(10 ** rng.uniform(-1, 2, 3)):
            p = groundstate(f, 2, t, t.sum(0), np.full(V, U)); q = sum(f.a) @ p / sqrt(V); n0 = q @ q / 2; lo, hi = 0., e[0]
            for _ in range(200):
                m = (lo + hi) / 2; lo, hi = (m, hi) if 1 / m - (1 / (e - m)).sum() > V / U else (lo, m)
            worst = max(worst, abs(n0 - 1 / (1 + (lo ** 2 / (e - lo) ** 2).sum()))); mono &= n0 < last; last = n0
    return worst, mono
def trap():                                         # -d^2 + x^2 + 4 delta(x_i - x_j) on a lattice of step h; illustration of the continuum limit
    import scipy.sparse as sp; from scipy.sparse.linalg import eigsh; from itertools import combinations_with_replacement as cwr
    L = 4.5; out = []
    for M in (17, 35):
        h = 2 * L / (M + 1); x = -L + h * np.arange(1, M + 1); E = [0.]
        for N in (1, 2, 3):
            B = list(cwr(range(M), N)); I = {b: i for i, b in enumerate(B)}; r = []; c = []; w = []; dg = np.zeros(len(B))
            for i, b in enumerate(B):
                occ = {k: b.count(k) for k in b}; dg[i] = sum(2 / h ** 2 + x[k] ** 2 for k in b) + sum(4 / h * m * (m - 1) / 2 for m in occ.values())
                for k, m in occ.items():
                    for l in (k - 1, k + 1):
                        if 0 <= l < M:
                            d = list(b); d.remove(k); d.append(l); r.append(I[tuple(sorted(d))]); c.append(i); w.append(-sqrt(m * (occ.get(l, 0) + 1)) / h ** 2)
            H = sp.csr_matrix((w, (r, c)), shape=(len(B),) * 2) + sp.diags(dg); E.append(float(eigsh(H, k=1, which='SA', v0=np.exp(-dg / 50))[0][0]) if N > 1 else np.linalg.eigvalsh(H.toarray())[0])
        out.append((h, E)); print(f'trap, step {h:.3f}: E(1..3) = {E[1]:.4f} {E[2]:.4f} {E[3]:.4f}, second differences {E[2] - 2 * E[1]:.4f} {E[3] + E[1] - 2 * E[2]:.4f}')
    return all(np.diff(E, 2).min() > 0 for _, E in out)

if __name__ == '__main__':
    if len(sys.argv) > 2:
        k = sys.argv[2]
        if k.startswith('delta'): n, b, low = spins((1.0001, 1.3) if k == 'delta-above' else (-1.3, -1.0001)); print(f'{k}: convexity violated in {b} of {n} systems, smallest second difference / scale {low:.3e}')
        else: n, bt, b, low, _ = convex(k, 300 if k == 'signs' else 100); print(f'{k}: E(N+1)+E(N-1) < 2E(N) in {b} of {n} cases, finite-time inequality violated {bt} times')
        print('REFUSED' if b else 'NOT REFUSED'); sys.exit(1 if b else 0)
    n, bt, be, low, z = convex(); print(f'random systems (some sites with hard cores): {n} second differences, {be} negative, smallest/scale {low:.1e}; finite-time inequality: {bt} violations; traces: Z_N^2 < Z_(N-1)Z_(N+1) in {z} cases')
    c, b = onsite_convex(); print(f'general convex on-site terms (no theorem): {c} systems, {b} with a negative second difference')
    c, b, lo = spins((-1, 1)); print(f'hard cores with |Delta| <= 1: {c} systems, {b} violations, smallest second difference / scale {lo:.1e}')
    m, b1, b2, b3, r = pairs(); print(f'pair amplitudes: {m} cases, violations {b1} (signature), {b2} (second moment), {b3} (condensate density); smallest ratio rho_0 / amplitude {r:.3f}')
    i = integers(); w, mono = twobosons(); print(f'two bosons: largest difference to the formula {w:.1e}, decreasing: {mono}'); table(); tr = trap()
    good = not (bt or be or b or b1 or b2 or b3) and i and w < 1e-9 and mono and tr; print('RESULT fock_float', 'PASS' if good else 'FAIL'); sys.exit(0 if good else 1)
