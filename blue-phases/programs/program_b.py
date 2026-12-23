# Program B.  Written separately from program A: no common code and other methods.  Python integers, fractions and numpy (int64) only.
#   stars      the fields are evaluated on an 8x8x8 (8x8) grid in real space, exactly in Q(sqrt2,sqrt3)
#   moments    the fields are evaluated on a 16^3 grid over prime fields; the integers are recovered by the Chinese remainder theorem
#   line       sign of the cubic in y by calculus            region    one-dimensional states by subdivision of the interval of a
#   constants  power series with rational remainder terms
# usage: program_b.py stars|fields|line|region|constants|controls
import sys, os, json, itertools
from fractions import Fraction as Fr
from math import isqrt
import numpy as np
D0 = os.path.dirname(os.path.abspath(__file__)); fields = lambda: json.load(open(os.path.join(D0, 'fields.json'))); cells = lambda: json.load(open(os.path.join(D0, 'cells.json')))
class No(Exception): pass
def sqrt_bounds(v, k=10 ** 15): v = Fr(v); n = isqrt(v.numerator * k * k // v.denominator); return Fr(n, k), Fr(n + 1, k)
ROOT6 = sqrt_bounds(6)[0]
# ---- moments ------------------------------------------------------------------------------------------------------------------------------
N = 16; GRID = np.array(list(itertools.product(range(N), repeat=3)))
def primes():
    p = 2 ** 31 - 15
    while True:
        if p % 16 == 1 and all(p % d for d in range(3, isqrt(p) + 1, 2)): yield p
        p -= 2
_g = primes(); PRIMES = [next(_g) for _ in range(5)]
def moments(T):
    ks = np.array([m[0] for m in T['modes']]); D = T['den']; d = {tuple(m[0]): (np.array(m[1], dtype=object), np.array(m[2], dtype=object)) for m in T['modes']}
    if abs(ks).max() > 3: raise No('frequency above 3')            # products of four fields have |n_i| <= 12 < 16: grid means are exact
    for k, (a, b) in d.items():
        if (a != a.T).any() or (b != b.T).any() or np.trace(a) or np.trace(b): raise No('coefficient at %s not symmetric and traceless' % (k,))
        o = d.get(tuple(-v for v in k))
        if o is None or (o[0] != a).any() or (o[1] != -b).any(): raise No('field not real at %s' % (k,))
    # cubic symmetry P4_232, on the coefficients: c(Rk) = exp(-i Rk.s) R c(k) R^T
    for R, s in (([[0, 1, 0], [1, 0, 0], [0, 0, -1]], (2, 2, 2)), ([[0, 0, 1], [1, 0, 0], [0, 1, 0]], (0, 0, 0)), ([[-1, 0, 0], [0, -1, 0], [0, 0, 1]], (0, 0, 0))):
        R = np.array(R)
        for k, (a, b) in d.items():
            kk = R @ np.array(k); a1, b1 = R @ a @ R.T, R @ b @ R.T
            for _ in range(int(-(kk @ np.array(s))) % 4): a1, b1 = -b1, a1
            o = d.get(tuple(int(v) for v in kk))
            if o is None or (o[0] != a1).any() or (o[1] != b1).any(): raise No('symmetry broken at %s' % (k,))
    res = []
    for p in PRIMES:
        g = next(g for g in range(2, 99) if pow(g, (p - 1) // 2, p) == p - 1); w = pow(g, (p - 1) // 16, p); I = pow(w, 4, p); W = np.array([pow(w, e, p) for e in range(16)], dtype=np.int64)
        ph = W[(GRID @ ks.T) % 16]; c = np.array([[(int(d[tuple(k)][0][i, j]) + I * int(d[tuple(k)][1][i, j])) % p for i in range(3) for j in range(3)] for k in ks.tolist()], dtype=np.int64)
        def val(cc):
            s = np.zeros((len(GRID), 9), dtype=np.int64)
            for m in range(len(ks)): s = (s + ph[:, m, None] * cc[m] % p) % p
            return s
        Q = val(c); der = [val(c * (I * (ks[:, a] % p) % p)[:, None] % p) for a in range(3)]; mean = lambda v: int(v.sum()) % p * pow(N ** 3, -1, p) % p
        q2 = (Q * Q % p).sum(1) % p; G = sum((e * e % p).sum(1) for e in der) % p; H = 0; M3 = 0
        for i in range(3):
            u, v = (i + 1) % 3, (i + 2) % 3
            for j in range(3): H = (H + Q[:, 3 * i + j] * ((der[u][:, 3 * v + j] - der[v][:, 3 * u + j]) % p)) % p
        for i, j, k in itertools.product(range(3), repeat=3): M3 = (M3 + Q[:, 3 * i + j] * Q[:, 3 * j + k] % p * Q[:, 3 * k + i]) % p
        res.append([mean(v) for v in (q2, G, H, M3, q2 * q2 % p)])
    P = 1
    for p in PRIMES: P *= p
    S = sum(sum(abs(int(v)) for v in a.ravel()) + sum(abs(int(v)) for v in b.ravel()) for a, b in d.values())
    if 2 * max(S ** 4, 27 * S * S) >= P: raise No('coefficients too large for the primes')           # |M4| <= S^4 etc. in units of 1/den
    out = []
    for c, e in zip(range(5), (2, 2, 2, 3, 4)):
        x = sum(r[c] * (P // p) * pow(P // p, -1, p) for r, p in zip(res, PRIMES)) % P; x = x - P if x > P // 2 else x; out.append(Fr(x, D ** e))
    r = Fr(*T['r']); return dict(M2=out[0], G=out[1] * r ** 2, H=out[2] * r, M3=out[3], M4=out[4])
def E(m, x, t):
    if m['M3'] <= 0: raise No('sign of tr Q^3')
    return t * m['M2'] / 4 + x * (m['G'] / 4 + m['H'] / 2) - ROOT6 * m['M3'] + m['M4']
# ---- one-dimensional states: h(a) = t a^2/4 + a^3 + a^4 and, where 3a - 2a^2 >= d, h(a) - (3a-2a^2-d)^2/4 ------------------------------------
def one_dim_above(x, t, e, tiny=Fr(1, 2 ** 40)):
    t, e = Fr(t), Fr(e); d = (t - x) / 4; w = lambda a: 3 * a - 2 * a * a
    if e > 0 or t < -8: return False                   # for |a| >= 3.5 and t >= -8: h = a^2(t/4+a+a^2) > 0 >= e
    def lower(lo, hi):                                 # lower bound on [lo,hi] around the midpoint; |h''| and |g''| bounded there
        c, r = (lo + hi) / 2, (hi - lo) / 2; A = max(abs(lo), abs(hi)); h = c * c * (t / 4 + c + c * c); h1 = t * c / 2 + 3 * c * c + 4 * c ** 3
        b1 = h - abs(h1) * r - (abs(t) / 2 + 6 * A + 12 * A * A) * r * r / 2
        top = max(w(lo), w(hi), Fr(9, 8) if lo <= Fr(3, 4) <= hi else w(lo))
        if top < d: return b1
        g = 4 * c ** 3 + (x - 9) / 4 * c * c + Fr(3, 2) * d * c - d * d / 4; g1 = 12 * c * c + (x - 9) / 2 * c + Fr(3, 2) * d
        return min(b1, g - abs(g1) * r - (24 * A + abs(x - 9) / 2) * r * r / 2)
    if 9 - 8 * d >= 0 and (sqrt_bounds(9 - 8 * d)[1] > 11 or t < -8): return False
    todo = [(Fr(i, 8), Fr(i + 1, 8)) for i in range(-28, 28)]                                            # [-3.5,3.5] contains the set w >= d because sqrt(9-8d) <= 11
    while todo:
        lo, hi = todo.pop()
        if lower(lo, hi) > e: continue
        if hi - lo < tiny: return False
        c = (lo + hi) / 2; todo += [(lo, c), (c, hi)]
    return True
def check_vertex(m, k, t, where):
    e = E(m, Fr(k) ** 2, Fr(t))
    if not (e < 0 and one_dim_above(Fr(k) ** 2, Fr(t), e)): raise No('one-dimensional state not excluded, ' + where)
    return e
def line(m, a, b):  # E at t = (y^3+3y^2-2)/2, kappa^2 = 3(y^2-1); derivative y(2 c2 + 3 c3 y) with c3 > 0, so the maximum over [a,b] is at an end
    val = [E(m, 3 * (y * y - 1), (y ** 3 + 3 * y * y - 2) / 2) for y in (a, b)]
    if max(val) >= 0: raise No('energy on the line %.3g at one end' % float(max(val)))
    return max(val)
# ---- stars: numbers a + b sqrt2 + c sqrt3 + d sqrt6 -------------------------------------------------------------------------------------------
class Z:
    def __init__(s, *v): s.v = tuple(Fr(x) for x in v) + (Fr(0),) * (4 - len(v))
    def __add__(s, o): return Z(*(x + y for x, y in zip(s.v, o.v)))
    def __sub__(s, o): return Z(*(x - y for x, y in zip(s.v, o.v)))
    def __mul__(s, o):
        a, b, c, d = s.v; e, f, g, h = o.v; return Z(a * e + 2 * b * f + 3 * c * g + 6 * d * h, a * f + b * e + 3 * (c * h + d * g), a * g + c * e + 2 * (b * h + d * f), a * h + d * e + b * g + c * f)
def star(vectors, dim):   # vectors: (integer frequency, b = n x z) of one of each pair k,-k with e = (z - i b)/sqrt2; field = 2 Re sum e(x)e exp(i phase)
    h = Fr(1, 2); COS = [Z(1), Z(0, h), Z(0), Z(0, -h), Z(-1), Z(0, -h), Z(0), Z(0, h)]; z = [Z(0), Z(0), Z(1)]; tot = [Z(0)] * 3
    A = [(k, [[(z[i] * z[j] - b[i] * b[j]) for j in range(3)] for i in range(3)], [[z[i] * b[j] + b[i] * z[j] for j in range(3)] for i in range(3)], R) for k, b, R in vectors]
    for x in itertools.product(range(8), repeat=dim):
        Q = [[Z(0)] * 3 for _ in range(3)]
        for k, P, S, R in A:      # 2 Re (1/2)(P - i S)(cos + i sin) = P cos + S sin, then rotated by R
            f = sum(u * v for u, v in zip(k, x)); c, s = COS[f % 8], COS[(f - 2) % 8]; X = [[P[i][j] * c + S[i][j] * s for j in range(3)] for i in range(3)]
            for i in range(3):
                for j in range(3): (i1, s1), (j1, s2) = R[i], R[j]; Q[i][j] = Q[i][j] + (X[i1][j1] if s1 * s2 > 0 else Z(0) - X[i1][j1])
        q2 = tr = Z(0)
        for i in range(3):
            for j in range(3):
                q2 = q2 + Q[i][j] * Q[i][j]
                for l in range(3): tr = tr + Q[i][j] * Q[j][l] * Q[l][i]
        tot = [tot[0] + q2, tot[1] + tr, tot[2] + q2 * q2]
    n = 8 ** dim; return [Z(*(v / n for v in y.v)) for y in tot]
def stars():
    h = Fr(1, 2); b = [Z(0, h), Z(0, -h), Z(0)]; Id = [(0, 1), (1, 1), (2, 1)]; vec = {}
    for perm in itertools.permutations(range(3)):                       # rotations of the cube: signed permutation matrices with determinant one
        for sg in itertools.product((1, -1), repeat=3):
            sign = 1 if perm in ((0, 1, 2), (1, 2, 0), (2, 0, 1)) else -1
            if sign * sg[0] * sg[1] * sg[2] == 1: k = [0] * 3; [k.__setitem__(i, sg[i] * (1, 1, 0)[perm[i]]) for i in range(3)]; vec.setdefault(tuple(k), []).append([(perm[i], sg[i]) for i in range(3)])
    bcc = [(k, b, R[0]) for k, R in vec.items() if k > (0, 0, 0)]; assert len(vec) == 12 and len(bcc) == 6
    # the field in rotated coordinates uses the same b; for n = (1,1,0)/sqrt2: n x z = (1,-1,0)/sqrt2, and i n x (z - i b) = i b - z = -(z - i b)
    hexa = [((1, 0), [Z(0), Z(-1), Z(0)], Id), ((0, 1), [Z(0, 0, h), Z(h), Z(0)], Id), ((-1, -1), [Z(0, 0, -h), Z(h), Z(0)], Id)]
    for name, vs, dim, num, B2, G in (('bcc', bcc, 3, 12, Fr(529 * 2, 1024), Fr(499, 384)), ('hexagonal', hexa, 2, 6, Fr(729, 1024), Fr(233, 192))):
        M2, M3, M4 = star(vs, dim); cube = Z(6) * M3 * M3
        if M2.v != (num, 0, 0, 0) or cube.v != (B2 * num ** 3, 0, 0, 0) or M4.v != (G * num ** 2, 0, 0, 0) or float(M3.v[0] + M3.v[1] * Fr(1414, 1000) + M3.v[2] * Fr(1732, 1000) + M3.v[3] * Fr(2449, 1000)) <= 0: raise No('star ' + name)
        print('%s star: <|Q|^2> = %d, B^2 = %s, G = %s, B^2/G = %s' % (name, num, B2, G, B2 / G))
# ---- constants of Theorem 3, rational bounds (lower, upper) -----------------------------------------------------------------------------------
def rnd(p, k=10 ** 25): return Fr(p[0].numerator * k // p[0].denominator, k), Fr(-(-p[1].numerator * k // p[1].denominator), k)
def ex(v):                                              # exp of a rational number
    v = Fr(v); n = max(0, int(abs(v)) + 1); u = v / n if n else v; s, term = Fr(0), Fr(1)
    for j in range(1, 30): s += term; term *= u / j
    lo, hi = rnd((s - 2 * abs(term), s + 2 * abs(term))); a, b = Fr(1), Fr(1)
    for _ in range(n): a, b = rnd((a * lo, b * hi))
    return a, b
def atan_inv(q):  # arctan(1/q)
    s = Fr(0)
    for j in range(40): s += Fr((-1) ** j, (2 * j + 1) * q ** (2 * j + 1))
    return s, Fr(1, q ** 81)
def constants(kappa=30000, tau=Fr(78, 100)):
    a, ea = atan_inv(5); c, ec = atan_inv(239); pi = rnd((16 * (a - ea) - 4 * (c + ec), 16 * (a + ea) - 4 * (c - ec))); e = ex(1); rp = (sqrt_bounds(pi[0])[0], sqrt_bounds(pi[1])[1])
    # sup (p+1)p^2 e^{1-p^2}: the derivative vanishes at the only positive root of 2p^3+2p^2-3p-2
    q = lambda p: 2 * p ** 3 + 2 * p * p - 3 * p - 2; lo, hi = Fr(1), Fr(2)
    for _ in range(30): mid = (lo + hi) / 2; lo, hi = (mid, hi) if q(mid) < 0 else (lo, mid)
    s2 = (hi + 1) * hi ** 2 * ex(1 - lo * lo)[1]
    if s2 >= Fr(2063, 1000): raise No('second supremum')
    # 1 - p^2 e^{1-p^2} <= 1.122|p-1| on [0,9/10] and [11/10,2] by bisection: chi increases up to p = 1 and decreases afterwards; near p = 1, |chi'| <= 2(11/10)e^{19/100}(21/100) < 1.122
    chi = lambda p: p * p * ex(1 - p * p)[0]; F1 = Fr(1122, 1000); todo = [(Fr(0), Fr(9, 10)), (Fr(11, 10), Fr(2))]
    while todo:
        u, v = todo.pop(); far, near = (u, v) if v < 1 else (v, u)          # chi is smallest at the end far from 1, |p-1| at the end near to 1
        if 1 - chi(far) <= F1 * abs(near - 1): continue
        if v - u < Fr(1, 10 ** 6): raise No('first supremum near p = %.4f' % u)
        todo += [(u, (u + v) / 2), ((u + v) / 2, v)]
    if Fr(22, 10) * ex(Fr(19, 100))[1] * Fr(21, 100) >= F1: raise No('slope of chi')
    # N1 = int sqrt(z)|3-z|e^{-z}dz = 3 sqrt3 e^{-3}(1 + sum_n 6^n/(2n+1)!!) - (3/4) sqrt(pi)
    S, term = Fr(0), Fr(1)
    for n in range(70): S += term; term *= Fr(6, 2 * n + 3)
    r3, r2 = sqrt_bounds(3)[1], sqrt_bounds(2)[1]; N1 = 3 * r3 * ex(-3)[1] * (1 + S + 2 * term) - Fr(3, 4) * rp[0]
    if N1 >= Fr(15501, 10000): raise No('N1')
    sg, Sg = Fr(4, 1000), Fr(2, 100); w1, w3 = 1 / (2 * sg ** 2), 1 / (2 * Sg ** 2); s = 3 * (w1 ** 2 + 2 * w1 * w3) / (2 * w1 + w3); iC0 = 1 + sg ** 2 / (2 * Sg ** 2); rs = sqrt_bounds(s)
    n = 0
    while ex(n)[0] <= s: n += 1
    lo, hi = Fr(n - 1), Fr(n)                             # logarithm of s
    for _ in range(20): mid = (lo + hi) / 2; lo, hi = (mid, hi) if ex(mid)[1] <= s else (lo, mid)
    Ca = Fr(12072, 10000) * 2 * e[1] * (Fr(15501, 10000) * rp[1] * (rs[1] - 1) + pi[1] / 4 * (1 + 1 / rs[0]) + 4 / e[0] + hi); k = 1 + 2 * (1 - 1 / e[1]); k1 = 1 + 8 * ex(-2)[1] * (e[1] - 1)
    Cb = (7 + 8 / e[0]) * F1 * (3 + r2) + 2 * Fr(2063, 1000) * (k1 + 2 * k); b3 = 8 * k / (e[0] * s); eps = 5 * ex(-1 / (8 * Sg ** 2))[1]
    b = Fr(27, 32) * sqrt_bounds(1 + eps)[1] * iC0 + 2 * iC0 * (sg / 3 + 2 * r2 * r3 * sg ** 2 + r2 * r3 * Sg ** 3 / sg + r2 * ex(Fr(-2000))[1]) + b3; assert 1 / (32 * sg ** 2) < 2000 and ex(-1900)[1] < Fr(1, 10 ** 20)
    b += 2 * iC0 * r2 * Fr(1, 10 ** 20); C = Ca + Cb + 2 * iC0 * ((2 * sg + 2) / 3 + 2 * r2 * (6 * r3 * sg ** 2 + 2) + r2 * Sg / sg * (6 * r3 * Sg ** 2 + 2) + 4 * r2); cond = b * b / tau + C * C / kappa ** 2
    print('s = %.1f, b <= %.6f, C <= %.2f, sum of squares at kappa = %d, tau = %s: %.5f' % (s, b, C, kappa, float(tau), cond))
    if not (b < Fr(87364, 100000) and C < 4219): raise No('b or C')
    if cond >= 1: raise No('final inequality fails, %.3f > 1' % cond)
def main(what):
    if what == 'stars': stars()
    elif what == 'fields':
        for n, T in enumerate(fields()): m = moments(T); print('field %d %s vectors %d r %s moments %s' % (n, T['group'], len(T['modes']), Fr(*T['r']), ' '.join(str(m[k]) for k in ('M2', 'G', 'H', 'M3', 'M4'))), flush=True)
    elif what == 'line': n = cells()['line_field']; m = moments(fields()[n]); v = line(m, Fr(2029, 2000), Fr(2)); print('field %d, clearing line, y in [2029/2000, 2]: energy at most %.3g (largest value, at an end)' % (n, float(v)))
    elif what == 'region':
        FF = fields(); mem = {}; cnt = 0
        for S in cells()['strips']:
            for a in range(len(S['fields'])):
                n = S['fields'][a]; mem[n] = mem.get(n) or moments(FF[n])
                for side, k in (('left', S['kappa'][0]), ('right', S['kappa'][1])):
                    for t in S[side][a:a + 2]: check_vertex(mem[n], k, t, 'kappa %s t %s field %d' % (k, t, n)); cnt += 1
            if any(Fr(u) < Fr(v) for side in ('left', 'right') for u, v in zip(S[side], S[side][1:])) or not len(S['left']) == len(S['right']) == len(S['fields']) + 1: raise No('vertices not in order')
            print('kappa in [%s, %s]: proved from t = %s | %s to t = %s | %s with %d fields' % (*S['kappa'], S['left'][-1], S['right'][-1], S['left'][0], S['right'][0], len(S['fields'])), flush=True)
        print('%d vertices proved' % cnt)
    elif what == 'constants': constants()
    elif what == 'controls':
        def expect(name, word, f):
            try: f()
            except No as r:
                print('control, %s: REFUSED, %s' % (name, r))
                if word not in str(r): raise SystemExit('refused for another reason')
                return
            raise SystemExit('control accepted: ' + name)
        n = cells()['line_field']; T = fields()[n]; m = moments(T); a, b = Fr(2029, 2000), Fr(2)
        expect('mirror image of the field (wrong handedness)', 'energy on the line', lambda: line(dict(m, H=-m['H']), a, b))
        expect('no chirality: kappa = 0, t = 1', 'energy on the line', lambda: line(m, Fr(1), Fr(1)))
        expect('all amplitudes doubled', 'energy on the line', lambda: line(dict(M2=4 * m['M2'], G=4 * m['G'], H=4 * m['H'], M3=8 * m['M3'], M4=16 * m['M4']), a, b))
        def alter(both):
            U = json.loads(json.dumps(T)); k = U['modes'][0][0]
            for M in U['modes']:
                if M[0] == k or (both and M[0] == [-v for v in k]): M[1][0][0] += 40000; M[1][2][2] -= 40000
            return U
        expect('one coefficient altered', 'not real', lambda: moments(alter(False))); expect('one pair of coefficients altered', 'symmetry', lambda: moments(alter(True)))
        S = cells()['strips'][0]; mt = moments(fields()[S['fields'][0]]); expect('top vertex raised by 0.01', 'not excluded', lambda: check_vertex(mt, S['kappa'][0], Fr(S['left'][0]) + Fr(1, 100), 'raised vertex'))
        expect('Theorem 3 with kappa = 3000', 'final inequality', lambda: constants(3000))
    else: raise SystemExit('parts: stars fields line region constants controls')
    print('RESULT program_b %s OK' % what)
if __name__ == '__main__':
    try: main(sys.argv[1])
    except No as r: print('RESULT program_b %s FAIL: %s' % (sys.argv[1], r)); sys.exit(1)
