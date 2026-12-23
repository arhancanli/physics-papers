"""Program D: certificates of the second kind and the double gyroids of Theorem B, in exact rational arithmetic; positive definiteness by a Cholesky factorisation in ball arithmetic.
usage: program_d.py certificates [KAPPA ...] | cells
Variables: w0 = v, wn = d^n v, r0 = r = Lap v + v, rn = d^n r, a trailing c means the complex conjugate; d = d_x - i d_y, dbar = d_x + i d_y, d dbar = Lap.
Rules of differentiation, valid for solutions of kappa (Lap + 1) r + f'(v) + mu = 0:
   d wn = w(n+1),  d rn = r(n+1),  d wnc = r(n-1)c - w(n-1)c,  d rnc = dbar^(n-1) L,  L = -r - (f'(v) + mu)/kappa.
Checked: P = kappa r^2/2 + f(v) + mu v - c + Re dG has no derivative of order five and equals the sum of m* Q m over the blocks, as polynomials with rational coefficients; every Q is positive definite."""
import os, sys, json, time
from fractions import Fraction as F
from collections import defaultdict
from flint import arb, ctx, fmpq
here = os.path.dirname(os.path.abspath(__file__)); load = lambda n: json.load(open(os.path.join(here, n + '.json')))
V = ['w0', 'w1', 'w1c', 'w2', 'w2c', 'w3', 'w3c', 'w4', 'w4c', 'r0', 'r1', 'r1c', 'r2', 'r2c', 'w5', 'w5c', 'r3', 'r3c']; N = len(V); pos = {n: i for i, n in enumerate(V)}
CJ = [pos[n[:-1]] if n[-1] == 'c' else pos.get(n + 'c', i) for i, n in enumerate(V)]; ONE = (0,) * N
def mon(*names):
    e = [0] * N
    for n in names: e[pos[n]] += 1
    return tuple(e)
def conj(p): return {tuple(m[CJ[i]] for i in range(N)): v for m, v in p.items()}
def d(p, rule):                       # derivation of a polynomial
    out = defaultdict(F)
    for m, v in p.items():
        for i, k in enumerate(m):
            if k:
                q = m[:i] + (k - 1,) + m[i + 1:]
                for a, x in rule[V[i]].items(): out[tuple(map(sum, zip(q, a)))] += v * k * x
    return {m: v for m, v in out.items() if v}
def rules(kap, t, mu):
    L = {mon('r0'): F(-1), mon('w0'): -t / kap, mon('w0', 'w0'): F(1, 2) / kap, mon('w0', 'w0', 'w0'): F(-1, 6) / kap, ONE: -mu / kap}; one = lambda n: {mon(n): F(1)}
    R = {'w%d' % n: one('w%d' % (n + 1)) for n in range(5)}; R.update({'r%d' % n: one('r%d' % (n + 1)) for n in range(3)})
    low = lambda a, n: a + str(n) + ('c' if n else '')
    for n in range(1, 5): R['w%dc' % n] = {mon(low('r', n - 1)): F(1), mon(low('w', n - 1)): F(-1)}
    R['r1c'] = L; R['r2c'] = conj(d(conj(L), R)); return R          # dbar p = conj(d conj(p))
def positive(A):                      # Cholesky in ball arithmetic, 200 bits; True only if all pivots are certainly positive
    ctx.prec = 200; R = []; low = None
    for i, row in enumerate(A):
        r = []
        for j in range(i):
            s = arb(row[j])
            for k in range(j): s -= r[k] * R[j][k]
            r.append(s / R[j][j])
        s = arb(row[i])
        for x in r: s -= x * x
        if not s > 0: return False, i
        low = float(s.mid()) if low is None else min(low, float(s.mid())); r.append(s.sqrt()); R.append(r)
    return True, low
def check(C, D):
    kap, t, mu, c = (F(C[x]) for x in ('kappa', 't', 'mu', 'c')); assert D['variables'] == V[:14] and kap > 0; pad = lambda m: tuple(m) + (0,) * 4
    G = {pad(m): F(v) for m, v in zip(D['field_monomials'], C['field'])}; dG = d(G, rules(kap, t, mu)); P = defaultdict(F)
    for q in (dG, conj(dG)):
        for m, v in q.items(): P[m] += v / 2
    for m, v in ((mon('r0', 'r0'), kap / 2), (mon('w0', 'w0'), t / 2), (mon('w0', 'w0', 'w0'), F(-1, 6)), (mon('w0', 'w0', 'w0', 'w0'), F(1, 24)), (mon('w0'), mu), (ONE, -c)): P[m] += v
    if any(v and any(m[14:]) for m, v in P.items()): return False, 'a derivative of order five remains'
    piv = []
    for b, g in zip(D['blocks'], C['gram']):
        ms = [pad(m) for m in b['monomials']]; cs = [tuple(m[CJ[i]] for i in range(N)) for m in ms]
        for i in range(len(ms)):
            for j in range(len(ms)): P[tuple(map(sum, zip(cs[i], ms[j])))] -= F(g[max(i, j)][min(i, j)])
        ok, x = positive([[fmpq(*F(v).as_integer_ratio()) for v in r] for r in g])
        if not ok: return False, 'block of charge %d is not positive definite (pivot %d)' % (b['charge'], x + 1)
        piv.append(x)
    bad = sum(1 for v in P.values() if v)
    return bad == 0, ('identity exact, %d fields, 8 blocks positive definite, smallest pivot %.1e' % (len(G), min(piv)) if not bad else 'the polynomial identity fails in %d coefficients' % bad)
def energy(T):                        # E1, E2, S3, S4 of formula (4.1): convolution of the integer table
    D, g = T['den'], F(T['g']); c = {tuple(h): v for h, v in T['coef']}; assert all(c.get(tuple(-x for x in h)) == v for h, v in c.items()); w = defaultdict(int)
    for h, v in c.items():
        for k, x in c.items(): w[h[0] + k[0], h[1] + k[1], h[2] + k[2]] += v * x
    return sum(F(v * v) * (g * sum(x * x for x in h) - 1) ** 2 for h, v in c.items()) / 2 / D ** 2, F(w[0, 0, 0], 2 * D ** 2), F(sum(v * w[tuple(-x for x in h)] for h, v in c.items()), 6 * D ** 3), F(sum(v * w.get(tuple(-x for x in h), 0) for h, v in w.items()), 24 * D ** 4)
def cover(cells, reg):                # between neighbouring kappa the cells have two corners on each side, and on both sides they are stacked without gap from the lower to the upper boundary
    lo, hi = ([(F(k), F(t)) for k, t in reg[s]] for s in ('lower', 'upper')); used = 0
    for (k0, a0), (k1, a1), (_, b0), (_, b1) in zip(lo, lo[1:], hi, hi[1:]):
        S = sorted((sorted(F(t) for k, t in z['corners'] if F(k) == k0), sorted(F(t) for k, t in z['corners'] if F(k) == k1)) for z in cells if {F(k) for k, _ in z['corners']} == {k0, k1}); used += len(S)
        if any(len(x) != 2 or len(y) != 2 for x, y in S) or [x[0] for x, _ in S] + [b0] != [a0] + [x[1] for x, _ in S] or [y[0] for _, y in S] + [b1] != [a1] + [y[1] for _, y in S]: return False
    return used == len(cells)
if __name__ == '__main__':
    D = load('certificates-2'); al = True
    if sys.argv[1] == 'certificates':
        L = [C for C in D['certificates'] if not sys.argv[2:] or C['kappa'] in sys.argv[2:]]
        for C in L: ok, m = check(C, D); al &= ok; print('corner kappa', C['kappa'], 't', C['t'], 'mu', C['mu'], 'c', C['c'], 'PROVED' if ok else 'NOT PROVED', '|', m, flush=True)
        print('RESULT program D certificates of the second kind, %d corners' % len(L), 'OK' if al and L else 'FAIL')
    else:
        X, cells = load('gyroids'), load('cells-2'); c = {(F(C['kappa']), F(C['t'])): F(C['c']) for C in D['certificates']}
        for z in cells:
            T = X[z['crystal']]; assert all(any(h) for h, _ in T['coef']); e = energy(T); gap = min(c[F(k), F(t)] - (F(k) * e[0] + F(t) * e[1] - e[2] + e[3]) for k, t in z['corners']); al &= gap > 0
            print('crystal', z['crystal'], 'E1 %s E2 %s S3 %s S4 %s' % e); print('  smallest c - e = %.5f' % float(gap), 'OK' if gap > 0 else 'FAIL')
        o = cover(cells, load('region')['B']); al &= o; print('region of Theorem B covered', o); print('RESULT program D cells', 'OK' if al else 'FAIL')
