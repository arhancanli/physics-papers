"""Program F: certificates of the second kind and the double gyroids, from the statement of the lemmas only.  usage: program_f.py certificates [KAPPA ...] | cells
Jets V_ab = d^a dbar^b v (d = d_x - i d_y, dbar = d_x + i d_y, d dbar = Lap). The Euler-Lagrange equation kappa (Lap + 1)^2 v + f'(v) + mu = 0 is V22 = -2 V11 - V00 - (f'(V00) + mu)/kappa,
its dbar-derivative gives V23. Free jets: V_ab with min(a, b) <= 1. Variables of the file: wn = V_n0, wnc = V_0n, rn = V_(n+1)1 + V_n0, rnc = V_1(n+1) + V_0n.
Checked: kappa r0^2/2 + f(v) + mu v - c + (dG + conj dG)/2 minus the sum of m* Q m is the zero polynomial over Q, no jet of order five occurs, and all leading principal minors of every Q are positive (fraction-free elimination).
Gyroids: integer convolution on a dense array, symmetry with exact phases, margins, cover of the window."""
import sys, json, os
from fractions import Fraction as Fr
from itertools import product
from math import lcm
import numpy as np
from flint import fmpq_mpoly_ctx, Ordering, fmpq
here = os.path.dirname(os.path.abspath(__file__)); load = lambda n: json.load(open(os.path.join(here, n + '.json'))); Q = lambda x: fmpq(x.numerator, x.denominator)
AB = [(a, b) for a in range(6) for b in range(6) if min(a, b) <= 1 and a + b <= 5]; ring = fmpq_mpoly_ctx.get(['V%d%d' % x for x in AB], Ordering.lex); X = dict(zip(AB, ring.gens())); one = ring.constant(1); swap = [AB.index((b, a)) for a, b in AB]
def conj(p): return ring.from_dict({tuple(e[swap[i]] for i in range(len(AB))): c for e, c in p.to_dict().items()})
def bareiss(A):                       # integer symmetric matrix; True if and only if all leading principal minors are positive
    n = len(A); A = [r[:] for r in A]; prev = 1
    for k in range(n):
        if A[k][k] <= 0: return False
        for i in range(k + 1, n):
            for j in range(k + 1, i + 1): A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[j][k]) // prev
            for j in range(k + 1, i): A[j][i] = A[i][j]
        prev = A[k][k]
    return True
def check(C, D):
    kap, t, mu, c = [Fr(C[x]) for x in ('kappa', 't', 'mu', 'c')]; assert kap > 0; names = D['variables']; v = X[0, 0]
    f0 = v * v * Q(t / 2) - v ** 3 * fmpq(1, 6) + v ** 4 * fmpq(1, 24); f1 = v * Q(t) - v * v * fmpq(1, 2) + v ** 3 * fmpq(1, 6); f2 = one * Q(t) - v + v * v * fmpq(1, 2)
    fixed = {(2, 2): -2 * X[1, 1] - v - (f1 + one * Q(mu)) * Q(1 / kap), (2, 3): -2 * X[1, 2] - X[0, 1] - f2 * X[0, 1] * Q(1 / kap)}; dv = lambda a, b: X[a + 1, b] if (a + 1, b) in X else fixed[a + 1, b]
    def var(n):
        k = int(n[1]); bar = n.endswith('c')
        if n[0] == 'w': ab = (0, k) if bar else (k, 0); return X[ab], dv(*ab)
        a, b = ((1, k + 1), (0, k)) if bar else ((k + 1, 1), (k, 0)); return X[a] + X[b], dv(*a) + dv(*b)
    vs = [var(n) for n in names]; pw = [[one] for _ in names]
    def mono(m):
        r = one
        for i, k in enumerate(m):
            while len(pw[i]) <= k: pw[i].append(pw[i][-1] * vs[i][0])
            if k: r = r * pw[i][k]
        return r
    par = [ring.constant(0) for _ in names]; dG = ring.constant(0)
    for m, g in zip(D['field_monomials'], C['field']):
        g = Q(Fr(g))
        for i, k in enumerate(m):
            if k: q = list(m); q[i] -= 1; par[i] = par[i] + mono(q) * (g * k)
    for p, (_, y) in zip(par, vs): dG = dG + p * y
    r0 = X[1, 1] + v; P = r0 * r0 * Q(kap / 2) + f0 + v * Q(mu) - one * Q(c) + (dG + conj(dG)) * fmpq(1, 2); top = [i for i, x in enumerate(AB) if sum(x) == 5]
    if any(e[i] for e in P.to_dict() for i in top): return False, 'a derivative of order five remains'
    S = ring.constant(0); psd = True
    for b, g in zip(D['blocks'], C['gram']):
        n = len(g); A = [[Fr(g[max(i, j)][min(i, j)]) for j in range(n)] for i in range(n)]; M = [mono(m) for m in b['monomials']]; L = 1
        for i in range(n):
            row = ring.constant(0)
            for j in range(n):
                if A[i][j]: row = row + M[j] * Q(A[i][j])
                L = lcm(L, A[i][j].denominator)
            S = S + conj(M[i]) * row
        psd &= bareiss([[int(x * L) for x in r] for r in A])
    same = len((P - S).to_dict()) == 0
    return same and psd, ', '.join(['identity exact, %d terms' % len(P.to_dict()) if same else 'the identity fails', 'all principal minors positive' if psd else 'not positive definite'])
def energy(T):
    H = max(abs(x) for h, _ in T['coef'] for x in h); a = np.zeros((2 * H + 1,) * 3, np.int64)
    for h, v in T['coef']: a[tuple(np.array(h) + H)] += v
    assert a[H, H, H] == 0 and (a == a[::-1, ::-1, ::-1]).all(); n = int((a ** 2).sum()); assert n < 2 ** 62; w = np.zeros((4 * H + 1,) * 3, np.int64); K = 2 * H + 1      # v*v; its entries are at most n
    for h in product(range(K), repeat=3):
        if a[h]: w[h[0]:h[0] + K, h[1]:h[1] + K, h[2]:h[2] + K] += a[h] * a
    wo = w.astype(object); m3 = int((wo[H:H + K, H:H + K, H:H + K] * a.astype(object)).sum()); m4 = int((wo * wo).sum()); assert int(w[2 * H, 2 * H, 2 * H]) == n; D = T['den']; g = Fr(T['g'])
    return sum(Fr(v * v) * (g * sum(x * x for x in h) - 1) ** 2 for h, v in T['coef']) / 2 / D ** 2, Fr(n, 2 * D ** 2), Fr(m3, 6 * D ** 3), Fr(m4, 24 * D ** 4)
def symmetric(T):                     # Ia-3d: generators (x, y, z) -> Rx + s; coefficient rule c(hR) = exp(2 pi i h.s) c(h)
    c = {tuple(h): v for h, v in T['coef']}; q = Fr(1, 4); z = Fr(0); h2 = Fr(1, 2); I = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]; neg = [[-x for x in r] for r in I]
    for R, s in (([[-1, 0, 0], [0, -1, 0], [0, 0, 1]], (h2, z, h2)), ([[-1, 0, 0], [0, 1, 0], [0, 0, -1]], (z, h2, h2)), ([[0, 0, 1], [1, 0, 0], [0, 1, 0]], (z, z, z)), ([[0, 1, 0], [1, 0, 0], [0, 0, -1]], (3 * q, q, q)), (neg, (z, z, z)), (I, (h2, h2, h2))):
        for h, v in c.items():
            ph = sum(a * b for a, b in zip(h, s)) % 1; k = tuple(sum(h[i] * R[i][j] for i in range(3)) for j in range(3))
            if ph not in (0, h2) or c.get(k, 0) != (v if ph == 0 else -v): return False
    return True
if __name__ == '__main__':
    D = load('certificates-2'); al = True
    if sys.argv[1] == 'certificates':
        L = [C for C in D['certificates'] if not sys.argv[2:] or C['kappa'] in sys.argv[2:]]
        for C in L: ok, m = check(C, D); al &= ok; print('corner kappa', C['kappa'], 't', C['t'], 'mu', C['mu'], 'c', C['c'], 'PROVED' if ok else 'NOT PROVED', '|', m, flush=True)
        print('RESULT program F certificates of the second kind, %d corners' % len(L), 'OK' if al and L else 'FAIL')
    else:
        X3 = load('gyroids'); cells = load('cells-2'); cc = {(Fr(C['kappa']), Fr(C['t'])): Fr(C['c']) for C in D['certificates']}
        for z in cells:
            T = X3[z['crystal']]; E = energy(T); ok = symmetric(T); m = min(cc[Fr(x), Fr(y)] - (Fr(x) * E[0] + Fr(y) * E[1] - E[2] + E[3]) for x, y in z['corners']); ok &= m > 0; al &= ok
            print('crystal', z['crystal'], 'E1 %s E2 %s S3 %s S4 %s' % E); print('  smallest c - e = %.5f' % float(m), 'OK' if ok else 'FAIL', flush=True)
        col = {k: sorted(t for q, t in cc if q == k) for k in sorted({k for k, _ in cc})}; K = list(col); want = [sorted([(K[i], col[K[i]][j]), (K[i], col[K[i]][j + 1]), (K[i + 1], col[K[i + 1]][j]), (K[i + 1], col[K[i + 1]][j + 1])]) for i in range(len(K) - 1) for j in range(4)]
        reg = load('region')['B']; cov = sorted(want) == sorted(sorted((Fr(x), Fr(y)) for x, y in z['corners']) for z in cells) and all(len(v) == 5 for v in col.values()) and [[(Fr(k), Fr(t)) for k, t in reg[s]] for s in ('lower', 'upper')] == [[(k, col[k][i]) for k in K] for i in (0, -1)]
        al &= cov; print('region of Theorem B covered', cov); print('RESULT program F cells', 'OK' if al else 'FAIL')
