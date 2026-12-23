"""Program A: verifies a certificate for H^2 >= Delta H, exactly where possible.

Rational arithmetic (fmpq) for the Gram matrices and the four-body blocks, ball arithmetic (arb) for the constants.
Usage: python3 -I verify_a.py ../certificate/torus.json
The equation numbers and the names (zeta, kappa, omega, eps, phi, P_H, P_C) are those of the paper.
"""
import json
import re
import sys
from flint import arb, ctx, fmpq, fmpq_mat, fmpz

ctx.prec = 300
LEAST = 9                                             # the theorem is for lam >= 9; smaller values are refused
MAX_KD, MAX_N = 25, 60                                # largest k_max + D_max and largest N_0 that are accepted


def fail(message):
    print('RESULT A REFUSED:', message)
    sys.exit(1)


def unexpected(kind, value, trace):
    sys.__excepthook__(kind, value, trace)
    print('RESULT A REFUSED: unexpected', kind.__name__)


sys.excepthook = unexpected                           # any other error is a refusal, too (return code 1)


def rational(text):
    p, _, q = text.partition('/')
    return fmpq(int(p), int(q or 1))


def fac(n):
    return fmpz.fac_ui(n)


def positive_definite(M):
    """Exact elimination: symmetric, and all pivots positive."""
    n = M.nrows()
    A = [[M[i, j] for j in range(n)] for i in range(n)]
    if any(A[i][j] != A[j][i] for i in range(n) for j in range(n)):
        return False
    for p in range(n):
        if not A[p][p] > 0:
            return False
        for i in range(p + 1, n):
            c = A[i][p] / A[p][p]
            if c != 0:
                for j in range(p + 1, n):
                    A[i][j] -= c * A[p][j]
    return True


# ---------------------------------------------------------------- the certificate: form
# A file that does not have exactly the form described in ../certificate/README.md is refused before anything is computed.
FRACTION, ENTRY = '[1-9][0-9]{0,39}(/[1-9][0-9]{0,39})?', '0|-?[1-9][0-9]{0,59}'


def unique(pairs):
    if len({name for name, _ in pairs}) < len(pairs):
        fail('a key appears twice')
    return dict(pairs)


def not_integer(text):
    fail('a number that is not an integer')


def keys(x, names, what):
    if type(x) is not dict or set(x) != set(names):
        fail('missing or unknown keys in ' + what)


def size(x, largest, what):
    if type(x) is not int or not 1 <= x <= largest:
        fail(what)
    return x


def text(pattern, x, what):
    if type(x) is not str or not re.fullmatch(pattern, x):
        fail(what)
    return x


try:
    with open(sys.argv[1], encoding='utf-8') as file:
        cert = json.load(file, object_pairs_hook=unique, parse_float=not_integer, parse_constant=not_integer)
except (OSError, ValueError, RecursionError):
    fail('not a readable JSON file')
keys(cert, ['q', 'lam', 'Dt', 'theta', 'families', 'b'], 'the file')
scale = fmpz(2) ** size(cert['q'], 200, 'q')
N0 = size(cert['Dt'], MAX_N, 'Dt')
plane = cert['lam'] is None
lam = None if plane else rational(text(FRACTION, cert['lam'], 'lam is not a positive fraction'))
if not (plane or lam >= LEAST):
    fail(f'lam is below {LEAST}')
theta = rational(text(FRACTION, cert['theta'], 'theta is not a positive fraction'))
if not theta < 1:
    fail('theta')

G = {}                      # t -> (rows, matrix with the entries G_ab sqrt(k_a! D_a! k_b! D_b!))
kmax = Dmax = 0
if type(cert['families']) is not dict:
    fail('families')
for name, family in cert['families'].items():
    t = int(text('0|-?[1-9][0-9]{0,2}', name, 'name of a family'))
    keys(family, ['basis', 'low'], f'the family t = {t}')
    rows, low = [], family['low']
    for a in family['basis'] if type(family['basis']) is list else fail('basis'):
        if a == 'T':
            if t != 0:
                fail('row T outside t = 0')
        elif not (type(a) is list and len(a) == 2 and type(a[0]) is type(a[1]) is int
                  and a[0] >= 0 and a[1] >= 0 and a[1] != 1 and a[1] - a[0] == t):
            fail('row not allowed')
        else:
            a = tuple(a)
            kmax, Dmax = max(kmax, a[0]), max(Dmax, a[1])
        rows.append(a)
    if len(set(rows)) != len(rows):
        fail('repeated row')
    if type(low) is not list or [len(r) if type(r) is list else 0 for r in low] != list(range(1, len(rows) + 1)):
        fail('shape of a Gram matrix')
    M = fmpq_mat(len(rows), len(rows))
    for i, r in enumerate(low):
        for j, v in enumerate(r):
            M[i, j] = M[j, i] = fmpq(int(text(ENTRY, v, 'a matrix entry is not an integer')), scale)
    G[t] = (rows, M)
if kmax + Dmax > MAX_KD:
    fail('k and D are too large for this program')
if N0 < Dmax:
    fail('N_0')
if {a for rows, _ in G.values() for a in rows} != {'T'} | {(k, D) for k in range(kmax + 1) for D in range(Dmax + 1) if D != 1}:
    fail('a row or a whole family is missing')
b = {}
keys(cert['b'], [str(n) for n in range(N0 + 1) if n != 1], 'b')
for name, values in cert['b'].items():
    n = int(name)
    if type(values) is not list or len(values) != n + 1:
        fail('shape of the allowances')
    b[n] = [fmpq(int(text(ENTRY, v, 'an allowance is not an integer')), scale) for v in values]
    if any(v < 0 for v in b[n]):
        fail('negative allowance')

for t, (rows, M) in G.items():
    if not positive_definite(M):
        fail(f'Gram matrix t = {t} not positive definite')
print('Gram matrices positive definite:', len(G), 'matrices, largest', max(len(r) for r, _ in G.values()),
      'rows, k <=', kmax, ', D <=', Dmax)

# ---------------------------------------------------------------- constants of the torus, for every shortest period >= lam
one = arb(1)


def omega(n):
    """lower bound of omega_n"""
    if plane:
        return fmpq(1)
    x = arb(lam * lam / 4)
    v = 1 - (-x).exp() * sum((x ** j / arb(fac(j)) for j in range(n + 1)), arb(0))
    return fmpq((v * arb(2) ** 80).lower().floor().unique_fmpz(), fmpz(2) ** 80)


def lattice_sum(h, step=20, last=8):
    """Upper bound of the sum of h(|g|) over non-zero lattice vectors.
    h decreases on [lam, oo), and h(r) <= h(r0) exp(-(r^2 - r0^2)/6) for r >= r0 = last*lam."""
    count = lambda x: (2 * x + 1) ** 2 - 1            # vectors with 0 < |g| <= x lam
    total, previous = arb(0), fmpq(0)
    for j in range(step * (last - 1)):
        now = count(1 + fmpq(j + 1, step))
        total += h(arb(lam) * arb(1 + fmpq(j, step))) * arb(now - previous)
        previous = now
    h0, square = h(arb(lam) * last), arb(lam) ** 2
    for m in range(last, last + 30):
        total += h0 * (-(square * (m * m - last * last)) / 6).exp() * (2 * m + 3) ** 2
    return total * (1 + arb(2) ** -60)


if plane:
    zeta, kap_plus, kap_minus = arb(0), one, one
else:
    zeta = lattice_sum(lambda r: (-r * r / 4).exp())
    zeta1 = lattice_sum(lambda r: (-r * r / 2).exp())
    kap_plus, kap_minus = 1 + zeta1, 1 - zeta1
images = {}


def image(k, l):
    """upper bound of I(k,l)"""
    if plane:
        return arb(0)
    k, l = min(k, l), max(k, l)
    if (k, l) not in images:
        if not 2 * lam * lam / 3 >= k + l:
            fail('the image bound is not monotone')
        c = [(arb(fac(k) * fac(l)).sqrt() / arb(fac(j) * fac(k - j) * fac(l - j)), k + l - 2 * j) for j in range(k + 1)]

        def h(r):
            beta = (arb(2) / 3).sqrt() * r
            v = sum((x * beta ** p for x, p in c), arb(0)) * (-beta * beta / 2).exp()
            return v if v < 1 else one
        images[k, l] = lattice_sum(h)
    return images[k, l]


def entry(M, rows, i, j):
    """|G_ab| in the normalisation of the paper"""
    s = one
    for a in (rows[i], rows[j]):
        if a != 'T':
            s *= arb(fac(a[0]) * fac(a[1]))
    return abs(arb(M[i, j])) / s.sqrt()


def phi(D):
    return (arb(D) / one.exp()) ** D / arb(fac(D)) if D else one


# ---------------------------------------------------------------- (F1): four-body blocks n <= N_0
# Coordinates x_d: the polynomial with the pair at x is sum_d x_d (x-y)^d (2x+y-3w)^(n-d), and
# u_d^2 = 12^(n+1) d! (n-d)! 8^(-d) x_d^2. Everything is rational in these coordinates.
memo = {}


def rot(k, l, e2):
    """R(k,l;e2) / (sqrt(k! l! e! e2!) 8^((k+l)/2)), a rational number"""
    if (k, l, e2) not in memo:
        s = fmpq(0)
        for j in range(min(k, l) + 1):
            m = e2 - k + j
            if m >= 0:
                s += fmpq((-1) ** m, fac(j) * fac(k - j) * fac(l - j) * fac(m) * fmpz(8) ** j * fmpz(3) ** (k + l - j + m))
        memo[k, l, e2] = s
    return memo[k, l, e2]


def power8(t):
    return fmpq(fmpz(8) ** t) if t >= 0 else fmpq(1, fmpz(8) ** (-t))


def space(n):
    """Basis (columns) of V_n in the coordinates x_d: symmetric in y and w, x_1 = 0, value 0 at y = w if n is odd."""
    P = []                                            # at x = 0: coefficient of y^(n-i) w^i in (-y)^d (y-3w)^(n-d)
    for d in range(n + 1):
        row = [fmpz(0)] * (n + 1)
        for i in range(n - d + 1):
            row[i] = (-1) ** d * fmpz.bin_uiui(n - d, i) * fmpz(-3) ** i
        P.append(row)
    eq = [[fmpq(P[d][i] - P[d][n - i]) for d in range(n + 1)] for i in range(n // 2 + 1)]
    if n >= 1:
        eq.append([fmpq(int(d == 1)) for d in range(n + 1)])
    if n % 2:
        eq.append([fmpq(sum(P[d], fmpz(0))) for d in range(n + 1)])
    E = fmpq_mat(len(eq), n + 1, [x for r in eq for x in r])
    red, rank = E.rref()
    pivots = [next(j for j in range(n + 1) if red[i, j] != 0) for i in range(rank)]
    free = [j for j in range(n + 1) if j not in pivots]
    N = fmpq_mat(n + 1, len(free))
    for c, j in enumerate(free):
        N[j, c] = fmpq(1)
        for i, p in enumerate(pivots):
            N[p, c] = -red[i, j]
    if free and any(v != 0 for v in (E * N).entries()):
        fail('null space')
    return N


dims = []
for n in range(N0 + 1):
    N = space(n)
    dims.append(N.ncols())
    if N.ncols() == 0:
        continue
    M = fmpq_mat(n + 1, n + 1)
    if n % 2 == 0:
        c = (1 - theta) * omega(n) * fmpq(fac(n), 2 * fmpz(3) ** n)
        for i in range(n + 1):
            for j in range(n + 1):
                M[i, j] += c * fmpq(1, fmpz(2) ** (i + j))
    for t, (rows, S) in G.items():
        for i, x in enumerate(rows):
            for j, y in enumerate(rows):
                if x == 'T' or y == 'T' or x[1] > n or y[1] > n:
                    continue
                v = rot(x[0], y[0], n - y[1])
                if v != 0:
                    v = S[i, j] * power8(-t) * fmpq(fac(n - x[1]) * fac(n - y[1])) * v / 2
                    M[x[1], y[1]] -= v
                    M[y[1], x[1]] -= v
    for d, v in enumerate(b.get(n, [])):
        M[d, d] += v * fmpq(fac(d) * fac(n - d), fmpz(8) ** d)
    if not positive_definite(N.transpose() * M * N):
        fail(f'four-body block n = {n}')
print('four-body blocks positive definite for n <=', N0, '; dimensions', *dims)

# ---------------------------------------------------------------- (F2): prices
k_D, eps = [fmpq(0)] * (Dmax + 1), [arb(0)] * (Dmax + 1)
for rows, M in G.values():
    for i, x in enumerate(rows):
        if x == 'T':
            continue
        k_D[x[1]] += M[i, i] / fmpq(fac(x[0]) * fac(x[1]))
        for j, y in enumerate(rows):
            if y != 'T':
                eps[x[1]] += entry(M, rows, i, j) * image(x[0], y[0])
rows0, M0 = G[0]
T = rows0.index('T')
for i, x in enumerate(rows0):
    if x != 'T':
        k_D[x[1]] += 2 * M0[T, i] / fmpq(fac(x[1]))
sum_a = arb(0)
for D in range(Dmax + 1):
    if D != 1:
        v = (arb(k_D[D] - 2 * fmpq((-1) ** D, fmpz(2) ** D)) + eps[D]).upper()
        if v > 0:
            sum_a += arb(v) / phi(D)
D = Dmax + 1 + Dmax % 2                               # the smallest odd D > Dmax
while D < Dmax + 100:
    last = arb(2) ** (1 - D) / phi(D)
    sum_a += last
    D += 2
sum_a += last

sum_b = arb(0)
for n, values in b.items():
    for d, v in enumerate(values):
        sum_b += arb(v) / (phi(d) * phi(n - d))


def rot_moduli(k, l, e2):
    """sum of the moduli of the terms of R(k,l;e2)"""
    e, s = e2 + l - k, arb(0)
    if e < 0:
        return s
    for j in range(min(k, l) + 1):
        m = e2 - k + j
        if m >= 0:
            s += arb(8).sqrt() ** (k + l - 2 * j) / (arb(3) ** (k + l - j + m) * arb(fac(j) * fac(k - j) * fac(l - j) * fac(m)))
    return s * arb(fac(k) * fac(l) * fac(e) * fac(e2)).sqrt()


n_end = max(201, 12 * (kmax + Dmax))
tail = arb(0)
for rows, M in G.values():
    for i, x in enumerate(rows):
        for j, y in enumerate(rows):
            if x == 'T' or y == 'T':
                continue
            g = entry(M, rows, i, j)
            for n in range(N0 + 1, n_end + 1):
                last = g * rot_moduli(x[0], y[0], n - y[1]) / 2 * (
                    1 / (phi(x[1]) * phi(n - x[1])) + 1 / (phi(y[1]) * phi(n - y[1])))
                tail += last
            tail += last                              # the ratio of consecutive terms is below 1/2 from here on

cube, four = (arb(3) / 2 * kap_plus, arb(3) / 2 * kap_plus ** 2 / (kap_minus * (1 - zeta))), \
             (4 * kap_plus ** 2, 8 * kap_plus ** 4 / (kap_minus ** 2 * (1 - zeta)))
P_H = cube[0] * sum_a + four[0] * (sum_b + tail)
P_C = cube[1] * sum_a + four[1] * (sum_b + tail)
G_TT = arb(M0[T, T])
Delta = 1 - zeta - G_TT - P_H
f = lambda x: float(x.mid())
print(f'zeta {f(zeta):.2e}  G_TT {f(G_TT):.6f}  price of a {f(cube[0] * sum_a):.6f}  price of b, n <= {N0}: {f(four[0] * sum_b):.6f}'
      f'  n > {N0}: {f(four[0] * tail):.6f}')
print(f'P_C {f(P_C):.6f}  theta {f(arb(theta)):.6f}  Delta {f(Delta):.6f}')
if not P_C <= arb(theta):
    fail('P_C exceeds theta')
if not Delta > 0:
    fail('Delta')
digits = (Delta * 10 ** 5).lower().floor().unique_fmpz()
print(f'RESULT A VERIFIED: H^2 >= {int(digits) / 1e5:.5f} H,', 'plane' if plane else
      f'every torus with shortest period >= {cert["lam"]} sqrt2 magnetic lengths')
