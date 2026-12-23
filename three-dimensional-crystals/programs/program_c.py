"""Program C (written by an AI system that had no part in the work, from Lemmas 2.1 and 2.2 of the paper only): exact integers and rational polynomials, no rounding.
phi and psi are differentiated by a rule for U^i Q^j W^-m. The inequality is proved on [a,b] x [0,infinity] in the variable Q = w/(1-w), so that no separate chart at infinity is needed.
usage: program_c.py certificates planar|layers [KAPPA ...]
       program_c.py cells                   energies of the crystals by integer polynomial multiplication, comparison at the corners
needs python-flint
"""
import sys, json, os
from fractions import Fraction as F
from math import comb, lcm
import numpy as np, flint
ctx = flint.fmpq_mpoly_ctx.get(['U', 'Q'], 'lex'); gU, gQ = ctx.gens()
q = lambda x: flint.fmpq(F(x).numerator, F(x).denominator)

class Rat:
    """sum over m of p_m(U,Q)/W^m with W = 1 + e(U^2+Q)"""
    def __init__(s, d): s.d = d
    def __add__(s, o):
        r = dict(s.d)
        for m, p in o.d.items(): r[m] = r[m] + p if m in r else p
        return Rat(r)
    def times(s, p): return Rat({m: a * p for m, a in s.d.items()})
    def dU(s, e): return Rat({m: p.derivative(0) for m, p in s.d.items()}) + Rat({m + 1: p * gU * q(-2 * m * e) for m, p in s.d.items() if m})
    def dQ(s, e): return Rat({m: p.derivative(1) for m, p in s.d.items()}) + Rat({m + 1: p * q(-m * e) for m, p in s.d.items() if m})
    def num(s, W, n): return sum((p * W ** (n - m) for m, p in s.d.items()), 0 * gU)       # numerator over W^n

def poly(p): return {tuple(int(a) for a in k): F(int(v.p), int(v.q)) for k, v in p.to_dict().items() if v != 0}

def bernstein(c, a, b):        # power coefficients -> Bernstein coefficients on [a,b]
    d = len(c) - 1; w = b - a; s = [w ** k * sum(c[r] * comb(r, k) * a ** (r - k) for r in range(k, d + 1)) for k in range(d + 1)]
    return [sum(F(comb(k, r), comb(d, r)) * s[r] for r in range(k + 1)) for k in range(d + 1)]

def cut(B):                    # halve along axis 0; both halves are multiplied by the same positive integer 2^d
    d = B.shape[0] - 1; cur = B; L = [cur[0] * 2 ** d]; R = [cur[d] * 2 ** d]
    for r in range(1, d + 1): cur = cur[:-1] + cur[1:]; L.append(cur[0] * 2 ** (d - r)); R.append(cur[-1] * 2 ** (d - r))
    return np.array(L, dtype=object), np.array(R[::-1], dtype=object)

def positive(p, a, b, limit=20000):      # p > 0 on [a,b] x [0,infinity], leading coefficient in Q included
    n = max(i for i, _ in p); m = max(j for _, j in p); C = [[F(0)] * (n + 1) for _ in range(m + 1)]
    for (i, j), v in p.items(): C[j][i] += v
    B = [[x / comb(m, j) for x in bernstein(C[j], a, b)] for j in range(m + 1)]; den = lcm(*(x.denominator for r in B for x in r))
    stack = [np.array([[int(x * den) for x in r] for r in B], dtype=object)]; N = 0
    while stack:
        B = stack.pop(); N += 1
        if min(B[0, 0], B[0, -1], B[-1, 0], B[-1, -1]) <= 0: return False, N
        if B.min() > 0: continue
        if N > limit: return False, -N
        v0 = abs(B[1:] - B[:-1]).max(); v1 = abs(B[:, 1:] - B[:, :-1]).max(); stack += list(cut(B)) if v0 >= v1 else [x.T for x in cut(B.T)]
    return True, N

def raw(C, U, Q):              # floating point, derivatives by complex steps: left minus right side of the inequality, kappa + sigma, -sigma
    f = lambda z: float(F(z)); kap, t, c, mu, sc = (f(C[x]) for x in ('kappa', 't', 'c', 'mu', 's')); e = f(C['eps']) * sc * sc; k = C['k']; u = U * sc; g = Q * sc * sc; h = 1e-30
    ph = lambda co, s0, U, Q: s0 + sum(f(a) * U ** i * Q ** j for (i, j), a in zip(C['basis'], co)) / (1 + e * (U * U + Q)) ** k
    three = lambda co, s0: (ph(co, s0, U, Q).real, ph(co, s0, U + 1j * h, Q).imag / h / sc, ph(co, s0, U + 0j, Q + 1j * h).imag / h / sc ** 2)
    a, au, aq = three(C['a'], 0.); R = kap * u * u / 2 + t * u * u / 2 - u ** 3 / 6 + u ** 4 / 24 + mu * u - c + g * au
    if not C['b']: x = kap * u + a + 2 * g * aq; return R - x * x / 2 / kap, kap, 1.
    b, bu, bq = three(C['b'], f(C['s0'])); s = b + g * bq; x = kap * u + a + g * aq + g * bu / 2; y = g * aq - g * bu / 2; return R - x * x / 2 / (kap + s) - y * y / 2 / (-s), kap + s, -s

def setup(C):                  # numerators of T, kappa+sigma, -sigma over powers of W
    kap, t, c, mu, sc = (F(C[x]) for x in ('kappa', 't', 'c', 'mu', 's')); e = F(C['eps']) * sc * sc; k = C['k']; W = 1 + q(e) * (gU ** 2 + gQ); bs = C['basis']
    assert k == 3 and all(i + 2 * j <= 5 for i, j in bs) and e > 0
    ser = lambda co: Rat({k: sum((q(F(a)) * gU ** i * gQ ** j for (i, j), a in zip(bs, co)), 0 * gU)}); u = q(sc) * gU; g = q(sc ** 2) * gQ; one = 0 * gU + 1
    phi = ser(C['a']); pu = phi.dU(e).times(one * q(1 / sc)); pq = phi.dQ(e).times(one * q(1 / sc ** 2))
    R = Rat({0: q((kap + t) / 2) * u ** 2 - u ** 3 * q(F(1, 6)) + u ** 4 * q(F(1, 24)) + q(mu) * u - q(c)}) + pu.times(g)
    if not C['b']: x = Rat({0: q(kap) * u}) + phi + pq.times(2 * g); return 2 * q(kap) * R.num(W, 8) - x.num(W, 4) ** 2, None, None, W
    psi = ser(C['b']) + Rat({0: one * q(F(C['s0']))}); su = psi.dU(e).times(one * q(1 / sc)); s = psi + psi.dQ(e).times(gQ)
    x = Rat({0: q(kap) * u}) + phi + pq.times(g) + su.times(g * q(F(1, 2))); y = pq.times(g) + su.times(g * q(F(-1, 2)))
    P1 = (s + Rat({0: one * q(kap)})).num(W, 4); P2 = s.times(-one).num(W, 4); X, Y, RR = x.num(W, 4), y.num(W, 4), R.num(W, 4)
    return 2 * P1 * P2 * RR - P2 * X * X - P1 * Y * Y, P1, P2, W

def check(C):
    kap, t, c, mu, sc = (F(C[x]) for x in ('kappa', 't', 'c', 'mu', 's')); e = F(C['eps']) * sc * sc; k = C['k']; bs = C['basis']; T, P1, P2, W = setup(C); p = [kap, F(1)]
    if C['b']:                 # lower bounds p1, p2 of kappa+sigma and -sigma: guessed from samples, then proved for |U|<=1 and, with U=+-1/V, Q=M/V^2, for |U|>=1
        g = [raw(C, U, Q)[1:] for U in np.r_[np.linspace(-8, 8, 65), 40, -40, 1e3, -1e3] for Q in np.r_[np.linspace(0, 12, 49), 50, 500, 1e4, 1e7]]
        p = [F(int(float(min(z[n] for z in g)) * 8e5), 10 ** 6) for n in (0, 1)]
        if min(p) <= 0: return False, 'kappa+sigma or -sigma not positive'
        for nm, P, pp in (('kappa+sigma', P1, p[0]), ('-sigma', P2, p[1])):
            d = poly(P - q(pp) * W ** 4); assert all(8 - i - 2 * j >= 0 for i, j in d)
            for sg in (0, 1, -1):
                ok, n = positive(d if sg == 0 else {(8 - i - 2 * j, j): v * sg ** i for (i, j), v in d.items()}, F(-1) if sg == 0 else F(0), F(1))
                if not ok: return False, nm + ' fails in chart %d' % sg
    # large |u|: |U^i Q^j|/W^k <= r^(i+2j) with r^2 >= 1/e, so |x| <= kappa|u| + Xb, |y| <= Yb, |q phi_u| <= qu(a)
    r = F(int((float(1 / e)) ** .5 * 10 ** 6) + 2, 10 ** 6); assert r * r >= 1 / e; A = lambda co, g: sum(abs(F(a)) * g(i, j) for (i, j), a in zip(bs, co)); n = lambda i, j: r ** (i + 2 * j)
    qu = lambda co: A(co, lambda i, j: (i + 2 * k) * n(i, j) * r) * sc
    if C['b']: hs = qu(C['b']) / 2; Xb = A(C['a'], lambda i, j: (1 + j + k) * n(i, j)) + hs; Yb = A(C['a'], lambda i, j: (j + k) * n(i, j)) + hs
    else: Xb = A(C['a'], lambda i, j: (1 + 2 * j + 2 * k) * n(i, j)); Yb = F(0)
    lo = lambda z: z ** 4 / 24 - z ** 3 / 6 + (kap + t) / 2 * z * z - abs(mu) * z - c - qu(C['a']) - (kap * z + Xb) ** 2 / (2 * p[0]) - Yb ** 2 / (2 * p[1])
    d1 = lambda z: z ** 3 / 6 - z * z / 2 + (kap + t) * z - abs(mu) - kap * (kap * z + Xb) / p[0]; d2 = lambda z: z * z / 2 - z + kap + t - kap ** 2 / p[0]; z = F(4) * sc
    while not (lo(z) > 0 and d1(z) > 0 and d2(z) > 0 and z >= 1): z += sc
    U0 = int(z / sc); d = poly(T); cuts = [-U0, -4, -2, -1, 0, 1, 2, 3, 5, U0]; tot = 0
    for a, b in zip(cuts[:-1], cuts[1:]):
        ok, n1 = positive(d, F(a), F(b)); tot += abs(n1)
        if not ok: return False, 'inequality fails for U in [%d,%d]' % (a, b) if n1 > 0 else 'limit of boxes'
    smp = min(raw(C, U, Q)[0] for U in np.linspace(-3, 4, 141) for Q in np.linspace(0, 8, 81)); return True, '|U|<%d boxes %d, kappa+sigma >= %.4f, -sigma >= %.4f, smallest raw value at 11421 points %.1e' % (U0, tot, p[0], p[1], smp)

def energy(T):                 # Kronecker substitution: third and fourth moments are coefficients of integer polynomials
    co = {tuple(h): int(v) for h, v in T['coef']}; D = int(T['den']); g = F(T['g']); H = max(abs(x) for h in co for x in h); B = 8 * H + 1; sh = lambda h: (h[0] + H) + B * ((h[1] + H) + B * (h[2] + H))
    assert all(co.get(tuple(-x for x in h)) == v for h, v in co.items()) and (0, 0, 0) not in co; v = [0] * (sh((H, H, H)) + 1)
    for h, x in co.items(): v[sh(h)] = x
    p = flint.fmpz_poly(v); p2 = p * p; z = lambda n: n * H * (1 + B + B * B); p3 = int((p2 * p)[z(3)]); p4 = int((p2 * p2)[z(4)])
    return sum(F(x * x) * (g * sum(y * y for y in h) - 1) ** 2 for h, x in co.items()) / 2 / D ** 2, F(sum(x * x for x in co.values()), 2 * D ** 2), F(p3, 6 * D ** 3), F(p4, 24 * D ** 4)

if __name__ == '__main__':
    here = os.path.dirname(os.path.abspath(__file__)); load = lambda n: json.load(open(os.path.join(here, n + '.json'))); al = True; cert = load('certificates')
    if sys.argv[1] == 'certificates':
        L = [C for C in cert[sys.argv[2]] if not sys.argv[3:] or C['kappa'] in sys.argv[3:]]
        for C in L: ok, m = check(C); al &= ok; print('corner kappa', C['kappa'], 't', C['t'], 'c', C['c'], 'PROVED' if ok else 'NOT PROVED', '|', m, flush=True)
        print('RESULT program C certificates', *sys.argv[2:], '%d corners' % len(L), 'OK' if al and L else 'FAIL')
    else:
        X = load('crystals')
        for z in load('cells'):
            e = energy(X[z['crystal']]); V = {(C['kappa'], C['t']): F(C['c']) for C in cert['planar' if z['theorem'] == 'A' else 'layers']}
            gap = min(V[tuple(v)] - e[0] * F(v[0]) - e[1] * F(v[1]) + e[2] - e[3] for v in z['corners']); ok = gap > 0 and (e[0] == 0 or not z['all_larger_kappa']); al &= ok
            print('crystal', z['crystal'], 'E1 %s E2 %s S3 %s S4 %s' % e); print('  smallest c - e = %.3e' % float(gap), 'OK' if ok else 'FAIL')
        print('RESULT program C cells', 'OK' if al else 'FAIL')
