# Program A. Exact rational arithmetic on polynomials (Bargmann form): a_x = d/dz_x, a_x^* = multiplication by z_x.
# usage: words_exact.py            all tests; last line RESULT
#        words_exact.py control X  X = attraction | neighbour | signs : the same test with one hypothesis altered; prints REFUSED, exit 1
import sys, random, math
from fractions import Fraction as Q
from itertools import combinations
import numpy as np

def monos(V, N):
    if V == 1: return [(N,)]
    return [(k,) + r for k in range(N, -1, -1) for r in monos(V - 1, N - k)]
def fact(n):
    p = 1
    for k in n: p *= math.factorial(k)
    return p
def mul(f, g):
    h = {}
    for a, c in f.items():
        for b, d in g.items():
            e = tuple(i + j for i, j in zip(a, b)); h[e] = h.get(e, 0) + c * d
    return h
def unit(V, x): return tuple(1 if i == x else 0 for i in range(V))
def subst(f, M):                                   # f(z) -> f(Mz): the hopping step
    if not f: return {}
    V = len(M); pw = [[{(0,) * V: Q(1)}] for _ in range(V)]; top = max(sum(e) for e in f)
    for x in range(V):
        lin = {unit(V, y): M[x][y] for y in range(V) if M[x][y] != 0}
        for _ in range(top): pw[x].append(mul(pw[x][-1], lin))
    out = {}
    for e, c in f.items():
        if c == 0: continue
        p = {(0,) * V: c}
        for x in range(V): p = mul(p, pw[x][e[x]])
        for a, b in p.items(): out[a] = out.get(a, 0) + b
    return out
def onsite(f, q, r=None, bonds=()):                 # factor q_x^{n(n-1)/2}, optional r^{n_x n_y} on bonds
    out = {}
    for e, c in f.items():
        for x, k in enumerate(e): c = c * q[x] ** (k * (k - 1) // 2)
        if r is not None:
            for x, y in bonds: c = c * r ** (e[x] * e[y])
        if c != 0: out[e] = c
    return out
def chi(V, N): return {e: Q(1, fact(e)) for e in monos(V, N)}
def inner(f, g): return sum(c * g[e] * fact(e) for e, c in f.items() if e in g)
def diff(f, x):
    return {e[:x] + (e[x] - 1,) + e[x + 1:]: c * e[x] for e, c in f.items() if e[x]}
def add(f, g):
    h = dict(f)
    for e, c in g.items(): h[e] = h.get(e, 0) + c
    return h

# --- real-rootedness by a Sturm chain, exact
def trim(p):
    while p and p[-1] == 0: p.pop()
    return p
def rem(a, b):
    a = a[:]
    while len(a) >= len(b):
        k = a[-1] / b[-1]; s = len(a) - len(b)
        for i, c in enumerate(b): a[i + s] -= k * c
        a.pop(); trim(a)
        if not a: break
    return a
def allreal(p):                                     # p = [c0, c1, ...]; True iff every zero is real
    p = trim(p[:]); d = [i * c for i, c in enumerate(p)][1:]; ch = [p, d]
    while len(ch[-1]) > 1:
        r = [-c for c in rem(ch[-2], ch[-1])]
        if not trim(r): break
        ch.append(r)
    def var(s):
        v = [(c[-1] if s > 0 or len(c) % 2 else -c[-1]) for c in ch]; v = [x > 0 for x in v]
        return sum(a != b for a, b in zip(v, v[1:]))
    distinct = var(-1) - var(1); g = ch[-1]          # g = gcd(p, p')
    return distinct == (len(p) - 1) - (len(g) - 1)

# --- inertia of a symmetric rational matrix by elimination
def negatives(A):                                   # number of negative pivots; None if a pivot vanishes
    A = [r[:] for r in A]; n = len(A); k = 0
    for i in range(n):
        p = A[i][i]
        if p == 0: return None
        k += p < 0
        for j in range(i + 1, n):
            if A[j][i] != 0:
                m = A[j][i] / p; Ai = A[i]; Aj = A[j]
                for l in range(i, n): Aj[l] -= m * Ai[l]
    return k
def psd(A):                                         # positive semidefinite, exact
    A = [r[:] for r in A]; n = len(A); left = list(range(n))
    while left:
        if any(A[i][i] < 0 for i in left): return False
        piv = [i for i in left if A[i][i] > 0]
        if not piv: return all(A[i][j] == 0 for i in left for j in left)
        i = piv[0]; left.remove(i)
        for j in left:
            m = A[j][i] / A[i][i]
            for l in left: A[j][l] -= m * A[i][l]
    return True

# --- Hamiltonian on monomials: integer matrix elements; U = None means at most one particle at every site
def ham(V, N, t, v, U, W=None):                     # returns the symmetric form n! * H and the weights n!
    B = [e for e in monos(V, N) if U is not None or max(e) <= 1]; I = {e: i for i, e in enumerate(B)}
    H = [[Q(0)] * len(B) for _ in B]
    for e, j in I.items():
        d = sum(v[x] * e[x] for x in range(V))
        if U is not None: d += sum(U[x] * Q(e[x] * (e[x] - 1), 2) for x in range(V))
        if W: d += sum(w * e[x] * e[y] for (x, y), w in W.items())
        H[j][j] += d
        for (x, y), s in t.items():
            for a, b in ((x, y), (y, x)):           # a_a^* a_b z^e = e_b z^{e - b + a}
                if e[b]:
                    f = list(e); f[b] -= 1; f[a] += 1; f = tuple(f)
                    if f in I: H[I[f]][j] -= s * e[b]
    w = [fact(e) for e in B]
    return [[w[i] * H[i][j] for j in range(len(B))] for i in range(len(B))], w
def below(S, w, c):                                 # number of eigenvalues < c
    n = len(w); r = None; e = Q(0)
    while r is None:
        r = negatives([[S[i][j] - ((c + e) * w[i] if i == j else 0) for j in range(n)] for i in range(n)]); e += Q(1, 10 ** 9 + 7)
    return r
def ground(sys_, N, tol=Q(1, 4000)):                # certified bracket lo <= E(N) <= hi (up to 1e-8)
    if N == 0: return Q(0), Q(0)
    S, w = ham(sys_[0], N, *sys_[1:]); hi = min(S[i][i] / w[i] for i in range(len(w))) + tol; lo = hi - 1
    while below(S, w, lo) > 0: hi = lo; lo -= 2 * abs(lo) + 1
    while hi - lo > tol:
        m = (lo + hi) / 2
        if below(S, w, m) > 0: hi = m
        else: lo = m
    return lo - Q(1, 10 ** 8), hi + Q(1, 10 ** 8)

rnd = random.Random(20261223)
def rat(a, b, d=12): return Q(rnd.randint(a, b), d)
def hopmatrix(V, sign=1):                           # (1 + B/k)^2 with B >= 0 off the diagonal, B symmetric, positive diagonal
    B = [[Q(0)] * V for _ in range(V)]
    for x, y in combinations(range(V), 2):
        s = rnd.choice([0, 1, 1]) * rat(1, 12); B[x][y] = B[y][x] = s if sign > 0 else -s
    for x in range(V): B[x][x] = rat(3, 18)
    return [[sum(B[x][z] * B[z][y] for z in range(V)) for y in range(V)] for x in range(V)]
def word(f, V, steps, kind='', rec=None):
    # kind alters one hypothesis: attraction (q > 1), neighbour (r < 1 on the bonds of the graph), signs (hopping < 0)
    for M, q, r, bonds in rec: f = onsite(subst(f, M), q, r, bonds)
    return f
def recipe(V, steps, kind=''):
    out = []
    for _ in range(steps):
        q = [Q(rnd.randint(0, 12), 12) for _ in range(V)]
        if kind == 'attraction': q = [1 + Q(rnd.randint(1, 12), 12) for _ in range(V)]
        M = hopmatrix(V, -1 if kind == 'signs' else 1); r = None; bonds = ()
        if kind == 'neighbour': r = Q(rnd.randint(0, 6), 12); bonds = [(0, x) for x in range(1, V)]
        out.append((M, q, r, bonds))
    return out
def value(f): return sum(f.values())                # f(1,...,1) = <chi_N | f>

def test_words(kind='', cases=300):
    bad = 0; badroots = 0; lines = 0
    for _ in range(cases):
        V = rnd.choice([2, 3, 3, 4]); top = 5 if V < 4 else 4; rec = recipe(V, rnd.choice([2, 3]), kind)
        rec = rec + rec[::-1] if rnd.random() < .5 else rec
        d = [value(word(chi(V, N), V, 0, kind, rec)) for N in range(top + 1)]
        for N in range(1, top): lines += 1; bad += N * d[N] ** 2 < (N + 1) * d[N - 1] * d[N + 1]
        m = top; badroots += not allreal([Q(math.factorial(m), math.factorial(m - N)) * d[N] for N in range(m + 1)])
    return lines, bad, cases, badroots

def pairmatrix(L, R, V): return [[inner(L, diff(diff(R, x), y)) for y in range(V)] for x in range(V)]
def test_pairs(cases=60):
    bad = bad2 = 0
    for _ in range(cases):
        V = rnd.choice([2, 3, 4]); N = rnd.choice([2, 3, 4] if V < 4 else [2, 3])
        L = word(chi(V, N - 2), V, 0, '', recipe(V, 2)); R = word(chi(V, N), V, 0, '', recipe(V, 2))
        F = pairmatrix(L, R, V); g = [sum(r) for r in F]; s = sum(g)
        bad += not psd([[g[x] * g[y] - s * F[x][y] for y in range(V)] for x in range(V)]) or min(min(r) for r in F) < 0
        u = [rat(0, 12) for _ in range(V)]; D = lambda f: __import__('functools').reduce(add, [{e: u[x] * c for e, c in diff(f, x).items()} for x in range(V)])
        R1 = D(R); R2 = D(R1); bad2 += inner(R2, R2) * inner(R, R) > 2 * (1 - Q(1, N)) * inner(R1, R1) ** 2
    return cases, bad, bad2
def test_torus(cases=40):
    # groups Z2xZ2 (site x, addition = xor) and Z4: real characters are enough for the signs; exact chain for rho_0
    bad = 0
    for _ in range(cases):
        z4 = rnd.random() < .5; V = 4; N = rnd.choice([2, 3, 4]); recs = []
        for _ in range(2):
            rec = []
            for _ in range(2):
                c = [rat(6, 18), rat(0, 12), rat(0, 12), rat(0, 12)]
                if z4: c[3] = c[1]
                M = [[c[(x - y) % 4] if z4 else c[x ^ y] for y in range(4)] for x in range(4)]
                rec.append((M, [Q(rnd.randint(0, 12), 12)] * 4, None, ()))
            recs.append(rec)
        L = word(chi(4, N - 2), 4, 0, '', recs[0]); R = word(chi(4, N), 4, 0, '', recs[1]); f = [inner(L, diff(diff(R, 0), y)) for y in range(4)]
        if z4: hat = [sum(f), f[0] - f[2], f[0] - f[1] + f[2] - f[3], f[0] - f[2]]; bad += f[1] != f[3]
        else: hat = [sum(f[y] * (-1) ** bin(p & y).count('1') for y in range(4)) for p in range(4)]
        bad += any(h > 0 for h in hat[1:]) or -sum(hat[1:]) != hat[0] - 4 * f[0]
        R1 = add(add(diff(R, 0), diff(R, 1)), add(diff(R, 2), diff(R, 3))); rho = inner(R1, R1) / inner(R, R) / 16   # <a_0^* a_0>/V
        bad += rho ** 2 * 2 * (1 - Q(1, N)) < f[0] ** 2 / (inner(L, L) * inner(R, R))
    return cases, bad

def K4(U): return (4, {b: Q(-1) for b in combinations(range(4), 2)}, [Q(0)] * 4, [Q(U)] * 4)
def star(U, W): return (4, {(0, x): Q(1) for x in (1, 2, 3)}, [Q(0)] * 4, None if U is None else [Q(U)] * 4, {(0, x): Q(W) for x in (1, 2, 3)})
def spinstar(D): return (4, {(0, x): Q(1) for x in (1, 2, 3)}, [-3 * D, -D, -D, -D], None, {(0, x): 2 * D for x in (1, 2, 3)})
def second(s, N):                                   # certified bracket for E(N+1)+E(N-1)-2E(N)
    a, b, c = ground(s, N - 1), ground(s, N), ground(s, N + 1); return a[0] + c[0] - 2 * b[1], a[1] + c[1] - 2 * b[0]
def show(name, lohi): print(f'{name}: in [{float(lohi[0]):.4f}, {float(lohi[1]):.4f}]')

def counterexamples():
    ok = True
    for name, y, top in (('star, W=14, hard cores', star(None, 14), 3), ('complete graph, hopping -1, U=20', K4(20), 4)):   # Figure 1
        print(f'E(1), E(2), ... for {name}:', *(f'[{float(a):.4f}, {float(b):.4f}]' for a, b in (ground(y, N) for N in range(1, top + 1))))
    s = second((2, {(0, 1): Q(1)}, [Q(0)] * 2, [Q(-1, 2)] * 2), 1); show('attraction U=-1/2, one bond, N=1', s); ok &= s[1] < 0
    for U in (0, 1, 20): s = second(star(U, 14), 2); show(f'neighbour repulsion W=14, star, U={U}, N=2', s); ok &= s[1] < 0
    s = second(star(None, 14), 2); show('neighbour repulsion W=14, star, hard cores, N=2', s); ok &= s[1] < 0
    for U in (4, 20): s = second(K4(U), 3); show(f'hopping -1, complete graph on 4 sites, U={U}, N=3', s); ok &= s[1] < 0
    for D in (Q(1), Q(11, 4), Q(73, 60)):           # Delta^2+3 is a rational square: 2, 13/4, 127/60
        r = {Q(1): Q(2), Q(11, 4): Q(13, 4), Q(73, 60): Q(127, 60)}[D]; assert r * r == D * D + 3
        s = second(spinstar(D), 2); show(f'hard cores, star, Delta={D}, N=2 (formula {float(4 - 2 * r):.4f})', s); ok &= s[0] <= 4 - 2 * r <= s[1]
    return ok
def positive_cases(n=8):
    ok = True; low = 9
    for i in range(n):
        V = 3; t = {(0, 1): rat(1, 24), (1, 2): rat(1, 24), (0, 2): rat(0, 24)}; v = [rat(-24, 24) for _ in range(V)]; U = [rat(0, 60) for _ in range(V)]
        U[0] += 1
        for N in (1, 2, 3): s = second((V, t, v, U), N); ok &= s[0] > 0; low = min(low, s[0])
    print(f'random systems with all hypotheses: {3 * n} certified second differences, smallest lower bound {float(low):.4f}'); return ok

def table():                                        # numbers quoted in the paper; H on monomials, general eigensolver in floating point
    def state(V, N, t, v, U):
        S, w = ham(V, N, {b: Q(s) for b, s in t.items()}, [Q(x) for x in v], [Q(U)] * V); A = np.array([[float(x) for x in r] for r in S]) / np.array(w, float)[:, None]
        ev, vec = np.linalg.eig(A); B = monos(V, N); return np.real(ev), np.real(vec), B, np.array(w, float)
    def gamma(vec, B, w, V):
        I = {e: i for i, e in enumerate(B)}; G = np.zeros((V, V)); nn = (vec * vec * w).sum()
        for x in range(V):
            for y in range(V):
                for e, i in I.items():
                    if e[y]:
                        f = list(e); f[y] -= 1; f[x] += 1; j = I[tuple(f)]; G[x, y] += w[j] * vec[j] * e[y] * vec[i] / nn
        return G
    def cond(V, N, t, v, U):
        ev, X, B, w = state(V, N, t, v, U); return gamma(X[:, ev.argmin()], B, w, V)
    out = []
    D = Q('0.001'); T = {(0, 1): Q(1), (2, 3): Q('0.1'), (0, 2): D}; v = [1 + D, Q(1), Q('0.1') + D, Q('0.1')]
    for U in ('0.7', '0.85', '0.9', '1'): out.append(('dimers', U, cond(4, 5, T, v, U).sum() / 20))
    g = {1: Q('-4.987475'), 2: Q('5.012475'), 3: Q('4.987525')}; T = {(x, y): g[x ^ y] for x, y in combinations(range(4), 2)}
    for U in ('0.02', '0.05', '1'): out.append(('signs', U, cond(4, 3, T, [0] * 4, U).sum() / 12))
    for U in ('0.6', '1', '1.5'): out.append(('tilt', U, np.linalg.eigvalsh(cond(2, 4, {(0, 1): Q('0.02')}, [0, 1], U)).max()))
    for U in ('0', '1', '2', '4'):                   # two sites, two bosons, t = beta = 1
        ev, X, B, w = state(2, 2, {(0, 1): 1}, [0, 0], U); p = np.exp(-ev); p /= p.sum(); out.append(('warm', U, sum(p[k] * gamma(X[:, k], B, w, 2).sum() / 2 for k in range(3)) / 2))
    for n, U, x in out: print(f'TAB {n} U={U} {x:.6f}')

if __name__ == '__main__':
    if len(sys.argv) > 2:
        kind = sys.argv[2]; l, b, c, r = test_words(kind, 60)
        print(f'{kind}: finite-time inequality violated in {b} of {l} cases, {r} of {c} polynomials with non-real zeros')
        print('REFUSED' if b and r else 'NOT REFUSED'); sys.exit(1 if b and r else 0)
    l, b, c, r = test_words(); print(f'words: {l} finite-time inequalities, {b} violated; {c} polynomials in t, {r} with non-real zeros')
    n, p, g = test_pairs(); print(f'pairs: {n} cases, {p} violate the reversed Schwarz inequality, {g} violate the bound for the second moment')
    k, q = test_torus(); print(f'tori: {k} cases, {q} violations of signs, trace identity or bound for the condensate density')
    ok = counterexamples() & positive_cases(); table()
    good = not (b or r or p or g or q) and ok; print('RESULT words_exact', 'PASS' if good else 'FAIL'); sys.exit(0 if good else 1)
