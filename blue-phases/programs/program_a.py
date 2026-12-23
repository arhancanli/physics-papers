"""Program A.  Exact arithmetic with rational numbers (stars: the field Q(sqrt2,sqrt3,i)); constants of Theorem 3: interval arithmetic of mpmath.
usage: program_a.py PART      PART = stars | fields | line | region | constants | controls
Reads fields.json (trial fields) and cells.json (vertices of the region).  Nothing is taken from program B."""
import sys, os, json, math
from fractions import Fraction as F
from collections import defaultdict
HERE = os.path.dirname(os.path.abspath(__file__)); load = lambda n: json.load(open(os.path.join(HERE, n)))
S6 = F(24494897, 10 ** 7); assert S6 * S6 < 6           # rational lower bound of sqrt6
EPS = {(0, 1, 2): 1, (1, 2, 0): 1, (2, 0, 1): 1, (0, 2, 1): -1, (2, 1, 0): -1, (1, 0, 2): -1}; R3 = range(3)
class Refused(Exception): pass
def need(c, why):
    if not c: raise Refused(why)
# ---------------------------------------------------------------- moments of a trigonometric polynomial by convolution over the Gaussian integers
GENS = {'P4_232': [([[-1, 0, 0], [0, -1, 0], [0, 0, 1]], (0, 0, 0)), ([[0, 0, 1], [1, 0, 0], [0, 1, 0]], (0, 0, 0)), ([[0, 1, 0], [1, 0, 0], [0, 0, -1]], (2, 2, 2))]}
def moments(T, symmetry=True):
    D = T['den']; Q = {tuple(k): [[(a[i][j], b[i][j]) for j in R3] for i in R3] for k, a, b in T['modes']}
    for k, M in Q.items():
        need(all(M[i][j] == M[j][i] for i in R3 for j in R3) and all(sum(M[i][i][c] for i in R3) == 0 for c in (0, 1)), 'a coefficient is not symmetric and traceless')
        N = Q.get(tuple(-v for v in k)); need(N is not None and all(N[i][j] == (M[i][j][0], -M[i][j][1]) for i in R3 for j in R3), 'the field is not real')
    if symmetry:                                          # Q(Rx+s) = R Q(x) R^T, s in quarters of the cell
        for R, s in GENS[T['group']]:
            for k, M in Q.items():
                k2 = tuple(sum(R[i][j] * k[j] for j in R3) for i in R3); ph = -sum(k2[i] * s[i] for i in R3) % 4; X = [[[sum(R[i][a] * R[j][b] * M[a][b][c] for a in R3 for b in R3) for c in (0, 1)] for j in R3] for i in R3]
                rot = {0: lambda z: (z[0], z[1]), 1: lambda z: (-z[1], z[0]), 2: lambda z: (-z[0], -z[1]), 3: lambda z: (z[1], -z[0])}[ph]
                need(k2 in Q and all(Q[k2][i][j] == rot(X[i][j]) for i in R3 for j in R3), 'the field does not have the cubic symmetry')
    M2 = G = H = 0
    for k, M in Q.items():
        s = sum(z[0] ** 2 + z[1] ** 2 for row in M for z in row); M2 += s; G += s * sum(v * v for v in k)
        for (i, d, l), e in EPS.items():
            for j in R3: a, b = M[i][j], M[l][j]; H -= e * k[d] * (a[0] * b[1] - a[1] * b[0])
    W = defaultdict(lambda: [0] * 18); it = [(k, [z for row in M for z in row]) for k, M in Q.items()]     # W = Fourier coefficients of the matrix Q^2
    for k, M in it:
        for q, N in it:
            w = W[(k[0] + q[0], k[1] + q[1], k[2] + q[2])]
            for i in R3:
                for j in R3:
                    x = y = 0
                    for l in R3: a = M[3 * i + l]; b = N[3 * l + j]; x += a[0] * b[0] - a[1] * b[1]; y += a[0] * b[1] + a[1] * b[0]
                    w[6 * i + 2 * j] += x; w[6 * i + 2 * j + 1] += y
    M4 = sum((w[0] + w[8] + w[16]) ** 2 + (w[1] + w[9] + w[17]) ** 2 for w in W.values()); M3 = 0
    for k, M in it:
        w = W[tuple(-v for v in k)]; M3 += sum(M[3 * i + j][0] * w[6 * j + 2 * i] - M[3 * i + j][1] * w[6 * j + 2 * i + 1] for i in R3 for j in R3)
    r = F(*T['r']); return F(M2, D ** 2), F(G, D ** 2) * r * r, F(H, D ** 2) * r, F(M3, D ** 3), F(M4, D ** 4)
def energy(m, x, t):  # upper bound of the energy density at kappa^2 = x (exact but for sqrt6, which is rounded down)
    M2, G, H, M3, M4 = m; need(M3 > 0, 'tr Q^3 has the wrong sign'); return (t * M2 + x * (G + 2 * H)) / 4 - S6 * M3 + M4
# ---------------------------------------------------------------- the one-dimensional states: f(a,b) > e for all real a,b, by Sturm chains
def ev(p, x):
    s = F(0)
    for c in reversed(p): s = s * x + c
    return s
def sturm(p):
    ch = [p, [i * c for i, c in enumerate(p)][1:]]
    while len(ch[-1]) > 1:
        a, b = ch[-2][:], ch[-1]
        while len(a) >= len(b):
            q = a[-1] / b[-1]; n = len(a) - len(b)
            for i, c in enumerate(b): a[n + i] -= q * c
            a.pop()
        while a and a[-1] == 0: a.pop()
        if not a: break
        ch.append([-c for c in a])
    return ch
def roots(p, lo, hi):  # number of different real roots in (lo, hi]
    ch = sturm(p)
    def var(x): s = [v for v in (ev(c, x) for c in ch) if v]; return sum((a > 0) != (b > 0) for a, b in zip(s, s[1:]))
    return var(lo) - var(hi)
def positive(p, lo, hi): return ev(p, lo) > 0 and ev(p, hi) > 0 and roots(p, lo, hi) == 0
def above(x, t, e):   # every one-dimensional state has energy density > e at (kappa^2, temperature) = (x, t)
    d = (t - x) / 4; h = [-e, F(0), t / 4, F(1), F(1)]; B = 2 + abs(t) + abs(e)          # Cauchy bound for the roots of h
    if not positive(h, -B, B): return False
    disc = 9 - 8 * d
    if disc < 0: return True
    s = F(math.isqrt(int(disc * 10 ** 24)) + 1, 10 ** 12); return positive([-d * d / 4 - e, F(3, 2) * d, (x - 9) / 4, F(4)], (3 - s) / 4, (3 + s) / 4)
# ---------------------------------------------------------------- Theorem 2(b): the clearing line, y = sqrt(1+kappa^2/3)
def line(m, a, b):     # Bernstein coefficients of the cubic E(y) on [a,b]
    M2, G, H, M3, M4 = m; g = G + 2 * H; c = [-M2 / 4 - F(3, 4) * g - S6 * M3 + M4, F(0), F(3, 8) * M2 + F(3, 4) * g, M2 / 8]; h = b - a
    d = [ev(c, a), (c[1] + 2 * c[2] * a + 3 * c[3] * a * a) * h, (c[2] + 3 * c[3] * a) * h * h, c[3] * h ** 3]
    top = max(d[0], d[0] + d[1] / 3, d[0] + 2 * d[1] / 3 + d[2] / 3, sum(d)); need(top < 0, 'the energy on the line is not negative (bound %.3g)' % float(top)); return top
def cell(m, x, t, name):
    e = energy(m, x, t); need(e < 0 and above(x, t, e), 'a one-dimensional state is not excluded at %s' % name); return e
# ---------------------------------------------------------------- stars, exact in Q(sqrt2,sqrt3,i); basis 2^(a/2) 3^(b/2) i^c, index a+2b+4c
class K:
    __slots__ = 'v',
    def __init__(s, v): s.v = v
    def __add__(s, o): return K([x + y for x, y in zip(s.v, o.v)])
    def __neg__(s): return K([-x for x in s.v])
    def __mul__(s, o):
        r = [F(0)] * 8
        for i, x in enumerate(s.v):
            if x:
                for j, y in enumerate(o.v):
                    if y: r[i ^ j] += x * y * (2 if i & j & 1 else 1) * (3 if i & j & 2 else 1) * (-1 if i & j & 4 else 1)
        return K(r)
    def conj(s): return K([x if i < 4 else -x for i, x in enumerate(s.v)])
    def __eq__(s, o): return s.v == o.v
def el(i, x=1): v = [F(0)] * 8; v[i] = F(x); return K(v)
def sumk(it):
    s = el(0, 0)
    for z in it: s = s + z
    return s
mul = lambda A, B: [[sumk(A[i][l] * B[l][j] for l in R3) for j in R3] for i in R3]
def polar(n):          # e(x)e for the unit vector e with i n x e = -e; n in the plane
    z = [el(0, 0), el(0, 0), el(0)]; b = [n[1], -n[0], el(0, 0)]; e = [(z[i] + -(el(4) * b[i])) * el(1, F(1, 2)) for i in R3]
    c = [n[1] * e[2], -(n[0] * e[2]), n[0] * e[1] + -(n[1] * e[0])]; assert all(el(4) * c[i] == -e[i] for i in R3); return [[e[i] * e[j] for j in R3] for i in R3]
def star(d):
    M2 = sumk(z * z.conj() for M in d.values() for r in M for z in r); S = {}
    for k, M in d.items():
        for q, N in d.items():
            c = tuple(a + b for a, b in zip(k, q)); P = mul(M, N); S[c] = [[S[c][i][j] + P[i][j] for j in R3] for i in R3] if c in S else P
    M3 = sumk(M[i][j] * S[tuple(-a for a in k)][j][i] for k, M in d.items() if tuple(-a for a in k) in S for i in R3 for j in R3)
    tr = [W[0][0] + W[1][1] + W[2][2] for W in S.values()]; return M2, el(3) * M3, sumk(z * z.conj() for z in tr)
def stars():
    h = el(1, F(1, 2)); d = {(1, 1, 0): polar([h, h])}; todo = [(1, 1, 0)]
    while todo:
        k = todo.pop()
        for R, _ in GENS['P4_232']:
            RK = [[el(0, x) for x in r] for r in R]; k2 = tuple(sum(R[i][j] * k[j] for j in R3) for i in R3); M = mul(mul(RK, d[k]), [list(c) for c in zip(*RK)])
            if k2 in d: assert d[k2] == M
            else: d[k2] = M; todo.append(k2)
    assert len(d) == 12 and all(d[tuple(-a for a in k)] == [[z.conj() for z in r] for r in d[k]] for k in d)
    q = el(2, F(1, 2)); n = [[el(0), el(0, 0)], [el(0, F(-1, 2)), q], [el(0, F(-1, 2)), -q]]; hx = {}
    for v, k in zip(n, ((1, 0), (0, 1), (-1, -1))): hx[k] = polar(v); hx[tuple(-a for a in k)] = [[z.conj() for z in r] for r in hx[k]]
    for name, s, num, B2, G in (('bcc star, 12 vectors', d, 12, F(23 * 23 * 2, 32 * 32), F(499, 384)), ('hexagonal star, 6 vectors', hx, 6, F(27, 32) ** 2, F(233, 192))):
        M2, M3, M4 = star(s); need(M2 == el(0, num) and M3 * M3 == el(0, B2 * num ** 3) and M4 == el(0, G * num ** 2), 'constants of the ' + name)
        print('%s: B^2 = %s, G = %s, negative energy for t-kappa^2 < %s = %.6f' % (name, B2, G, B2 / G, float(B2 / G)))
    x = F(94, 100) ** 2; r = F(1066, 1000); y = F(113775, 100000); need(y * y <= 1 + x / 3 and (2 - y) ** 2 * (1 + y) / 2 < F(1587, 1996), 'closed form at 0.94'); print('at kappa = 0.94: t_ch - kappa^2 <= %.6f < 1587/1996' % float((2 - y) ** 2 * (1 + y) / 2))
def constants(kappa=30000, tau='0.78'):
    from mpmath import iv, mpf
    iv.dps = 30; I = iv.mpf; e = iv.exp(1); sg, Sg = I('0.004'), I('0.02'); up = lambda z: float(z.b)
    def sup(f, a, b, bound):   # f <= bound on [a,b], by bisection
        todo = [(a, b)]; n = 0
        while todo:
            a, b = todo.pop(); n += 1; need(n < 10 ** 5, 'supremum')
            if not f(I([a, b])).b <= bound: c = (a + b) / 2; todo += [(a, c), (c, b)]
        return n
    chi = lambda p: p * p * iv.exp(1 - p * p); b1, b2 = I('1.122'), I('2.063')
    n = sup(lambda p: 1 - chi(p) - b1 * (1 - p), 0., .9, 0) + sup(lambda p: 1 - chi(p) - b1 * (p - 1), 1.1, 2., 0) + sup(lambda p: 2 * p * iv.exp(1 - p * p) * abs(1 - p * p), .9, 1.1, 1.1) + sup(lambda p: (p + 1) * chi(p) - b2, 0., 3., 0)
    s, term = I(0), I(1)                         # N1 = 3 sqrt3 e^-3 (1 + sum 6^n/(2n+1)!!) - (3/4) sqrt pi
    for j in range(60): s += term; term = term * 6 / (2 * j + 3)
    N1 = 3 * iv.sqrt(3) * iv.exp(-3) * (1 + s + I([0, 2]) * term) - iv.sqrt(iv.pi) * 3 / 4; need(N1.b < 1.5501, 'N1')
    w1, w3 = 1 / (2 * sg ** 2), 1 / (2 * Sg ** 2); s = 3 * (w1 ** 2 + 2 * w1 * w3) / (2 * w1 + w3); C0 = 1 / (1 + sg ** 2 / (2 * Sg ** 2)); q = 1 + (2 / e) * (e - 1)
    Ca = I('1.2072') * 2 * e * (I('1.5501') * iv.sqrt(iv.pi) * (iv.sqrt(s) - 1) + iv.pi / 4 * (1 + 1 / iv.sqrt(s)) + 4 / e + iv.log(s))
    Cb = (7 + 8 / e) * b1 * (3 + iv.sqrt(2)) + 2 * b2 * (1 + 8 * iv.exp(-2) * (e - 1) + 2 * q); b3 = 8 * q / (e * s); ep = 5 * iv.exp(-1 / (8 * Sg ** 2)); r2, r3 = iv.sqrt(2), iv.sqrt(3)
    b = I(27) / 32 * iv.sqrt(1 + ep) / C0 + 2 / C0 * (sg / 3 + 2 * r2 * r3 * sg ** 2 + r2 * r3 * Sg ** 3 / sg + r2 * iv.exp(-1 / (32 * sg ** 2))) + b3
    C = Ca + Cb + 2 / C0 * ((2 * sg + 2) / 3 + 2 * r2 * (6 * r3 * sg ** 2 + 2) + r2 * Sg / sg * (6 * r3 * Sg ** 2 + 2) + 4 * r2); cond = b ** 2 / I(tau) + C ** 2 / I(kappa) ** 2
    print('intervals used for the suprema %d; N1 < %.5f; s = %.1f; b <= %.6f; C <= %.2f; condition at kappa = %s, tau = %s: %.5f' % (n, up(N1), up(s), up(b), up(C), kappa, tau, up(cond)))
    need(b.b < .87364 and C.b < 4219, 'b, C'); need(cond.b < 1, 'the final inequality fails (%.3f > 1)' % up(cond))
def main(part):
    if part == 'stars': stars()
    elif part == 'constants': constants()
    elif part == 'fields':
        for i, T in enumerate(load('fields.json')): m = moments(T); print('field %d %s vectors %d r %s moments %s' % (i, T['group'], len(T['modes']), F(*T['r']), ' '.join(map(str, m))), flush=True)
    elif part == 'line': i = load('cells.json')['line_field']; print('field %d: energy on the clearing line for 2029/2000 <= y <= 2 at most %.3g; kappa from %.4f to 3' % (i, float(line(moments(load('fields.json')[i]), F(2029, 2000), F(2))), math.sqrt(3 * (2029 / 2000) ** 2 - 3))); need(3 * (F(2029, 2000) ** 2 - 1) < F(9, 100), '0.3')
    elif part == 'region':
        ff = load('fields.json'); C = load('cells.json'); mm = {}; n = 0; low = 1
        for S in C['strips']:
            for j, i in enumerate(S['fields']):
                if i not in mm: mm[i] = moments(ff[i])
                for kap, T in ((S['kappa'][0], S['left']), (S['kappa'][1], S['right'])):
                    for t in (T[j], T[j + 1]):
                        e = cell(mm[i], F(kap) ** 2, F(t), 'kappa %s, t %s, field %d' % (kap, t, i)); n += 1; g = F(1, 2 ** 20)
                        while above(F(kap) ** 2, F(t), e + 2 * g): g *= 2
                        low = min(low, g)
            print('strip kappa %s to %s: t from %s / %s up to %s / %s, %d fields, all vertices proved' % (*S['kappa'], S['left'][-1], S['right'][-1], S['left'][0], S['right'][0], len(S['fields'])), flush=True)
        print('%d vertex tests; the smallest certified gap to the one-dimensional states is at least %.2g' % (n, float(low)))
    elif part == 'controls':
        T = load('fields.json')[load('cells.json')['line_field']]; m = moments(T); y1, y2 = F(2029, 2000), F(2); V = load('cells.json')['strips']
        def refuse(name, f):
            try: f()
            except Refused as r: print('control, %s: REFUSED, %s' % (name, r)); return
            print('control, %s: ACCEPTED' % name); raise SystemExit('a control was accepted')
        refuse('mirror image of the field (wrong handedness)', lambda: line((m[0], m[1], -m[2], m[3], m[4]), y1, y2))
        refuse('no chirality: kappa = 0, t = 1', lambda: line(m, F(1), F(1)))
        refuse('all amplitudes doubled', lambda: line((4 * m[0], 4 * m[1], 4 * m[2], 8 * m[3], 16 * m[4]), y1, y2))
        U = json.loads(json.dumps(T)); U['modes'][0][1][0][1] += 40000; U['modes'][0][1][1][0] += 40000; refuse('one coefficient altered', lambda: moments(U))
        U = json.loads(json.dumps(T)); k0 = U['modes'][0][0]
        for M in U['modes']:
            if M[0] in (k0, [-v for v in k0]): M[1][0][1] += 40000; M[1][1][0] += 40000
        refuse('one pair of coefficients altered', lambda: moments(U))
        S = V[0]; mt = moments(load('fields.json')[S['fields'][0]]); refuse('top vertex raised by 0.01', lambda: cell(mt, F(S['kappa'][0]) ** 2, F(S['left'][0]) + F(1, 100), 'the raised vertex'))
        refuse('Theorem 3 with kappa = 3000', lambda: constants(3000))
    else: raise SystemExit('unknown part')
    print('RESULT program_a %s OK' % part)
if __name__ == '__main__':
    try: main(sys.argv[1])
    except Refused as r: print('RESULT program_a %s FAIL: %s' % (sys.argv[1], r)); sys.exit(1)
