"""Program C: third verification of a certificate, written for the internal review from the text of the proof alone.

Ball arithmetic (arb) in the normalisation of the paper. V_n is parametrised by the variable P = sqrt(2/3) r + sqrt(1/3) rho,
which the exchange of y and w leaves unchanged, and M = sqrt(1/3) r - sqrt(2/3) rho, which changes its sign: the vectors are
sum_{i even} c_i P^(n-i) M^i, and u_1 = 0 is imposed by elimination. Positivity is shown by a congruence with a floating-point
matrix and Gershgorin discs in ball arithmetic. Usage: python3 -I verify_c.py ../certificate/torus.json
"""
import json
import math
import sys
import traceback
import numpy as np
from flint import arb, arb_mat, ctx, fmpz

ctx.prec = 400
LAST = 300                                            # the four-body tail is summed for N_0 < n <= LAST
LEAST = 9                                             # the theorem is for lam >= 9; smaller values are refused


def refuse(message):
    print('RESULT C REFUSED:', message)
    sys.exit(1)


def crash(*error):
    traceback.print_exception(*error)
    print('RESULT C REFUSED: unexpected', error[0].__name__)


sys.excepthook = crash                                # any other error is a refusal, too (return code 1)


def check(condition, message):
    if not condition:
        refuse(message)


def integer(v):
    """Is v a string with an integer of at most 60 characters in its usual form?"""
    return isinstance(v, str) and len(v) <= 60 and v.isascii() and v.removeprefix('-').isdigit() and v == str(int(v))


def quotient(text, what):
    """numerator and denominator, both positive"""
    parts = text.split('/') if isinstance(text, str) else []
    check(len(parts) in (1, 2) and all(integer(p) and int(p) > 0 for p in parts), what + ' is not a positive fraction')
    return int(parts[0]), int(parts[-1]) if len(parts) == 2 else 1


F = [arb(fmpz.fac_ui(i)) for i in range(LAST + 30)]
root8 = arb(8).sqrt()


def rotation(k, l, e2, moduli=False):
    """R(k,l;e2), or the sum of the moduli of its terms"""
    e = l + e2 - k
    if e < 0 or e2 < 0:
        return arb(0)
    total = arb(0)
    for j in range(min(k, l) + 1):
        m = e2 - k + j
        if m >= 0:
            x = (root8 / 3) ** (k + l - 2 * j) / arb(3) ** (j + m) / (F[j] * F[k - j] * F[l - j] * F[m])
            total += -x if m % 2 and not moduli else x
    return (F[k] * F[l] * F[e] * F[e2]).sqrt() * total


def positive(M):
    """Certified: if Z = L M L^T is positive definite for some matrix L, then so is M."""
    n = len(M)
    X = np.array([[float(M[i][j].mid()) for j in range(n)] for i in range(n)])
    if min(X[i, i] for i in range(n)) <= 0:
        return False
    s = 1 / np.sqrt(np.diag(X))
    try:
        L = np.linalg.inv(np.linalg.cholesky(X * s[:, None] * s[None, :])) * s[None, :]
    except np.linalg.LinAlgError:
        return False
    L = arb_mat([[arb(float(L[i, j])) for j in range(n)] for i in range(n)])
    Z = L * arb_mat(M) * L.transpose()
    return all(bool(Z[i, i] - sum((abs(Z[i, j]) for j in range(n) if j != i), arb(0)) > 0) for i in range(n))


def lattice_sum(f, lam, steps=250, top=6):
    """Sum over the non-zero lattice vectors of a decreasing f(|g|), by partial summation, with at most
    (2r/lam+1)^2 - 1 vectors of length <= r. Beyond top*lam every f used here is below exp(-|g|^2/8)."""
    total, f0 = arb(0), f(lam)
    for i in range(steps):
        r1 = lam * (1 + arb(top - 1) * (i + 1) / steps)
        f1 = f(r1)
        total += ((2 * r1 / lam + 1) ** 2 - 1) * (f0 - f1)
        f0 = f1
    return total + 200 * (-(top * lam) ** 2 / 16).exp()


def poisson(D):
    return (-arb(D)).exp() * arb(D) ** D / F[D] if D else arb(1)


def upper_positive_part(x):
    return arb(0) if x < 0 else arb(abs(x).upper())


# Form of the file. From the largest k and the largest D the complete list of blocks and rows is known; the file must have
# exactly these. Nothing is computed before all this is checked.
def has(x, names):
    return isinstance(x, dict) and sorted(x) == sorted(names)


try:
    with open(sys.argv[1], encoding='utf-8') as source:
        cert = json.load(source, object_pairs_hook=lambda p: dict(p) if len(dict(p)) == len(p) else refuse('two equal keys'))
except (OSError, ValueError, RecursionError):
    refuse('no JSON file')
check(has(cert, ('q', 'lam', 'Dt', 'theta', 'families', 'b')), 'entries of the file')
check(type(cert['q']) is int and 1 <= cert['q'] <= 200, 'q')
two, N0 = arb(2) ** cert['q'], cert['Dt']
check(type(N0) is int and 1 <= N0 <= 60, 'N_0')
p, q = quotient(cert['theta'], 'theta')
check(p < q, 'theta')
theta, lam = arb(p) / arb(q), None
if cert['lam'] is not None:
    p, q = quotient(cert['lam'], 'lam')
    check(p >= LEAST * q, f'lam smaller than {LEAST}')
    lam = arb(p) / arb(q)

blocks = cert['families']
check(isinstance(blocks, dict) and all(has(x, ('basis', 'low')) and isinstance(x['basis'], list) and isinstance(x['low'], list)
                                       for x in blocks.values()), 'families')
labels = [a for x in blocks.values() for a in x['basis'] if a != 'T']
check(labels and all(isinstance(a, list) and [type(c) for c in a] == [int, int] and min(a) >= 0 for a in labels), 'row not allowed')
K, Dm = max(a[0] for a in labels), max(a[1] for a in labels)
check(LAST >= 12 * (K + Dm), 'k and D too large for the tail sum')
check(N0 >= Dm, 'N_0')
complete = {str(t): [[k, k + t] for k in range(K + 1) if 0 <= k + t <= Dm and k + t != 1] for t in range(-K, Dm + 1)}
check(has(blocks, [t for t in complete if complete[t]]), 'blocks missing, repeated or not allowed')
families = {}
for name, x in blocks.items():
    n = len(x['basis'])
    check(sorted(a for a in x['basis'] if a != 'T') == complete[name] and x['basis'].count('T') == (name == '0'),
          f'rows of the block t = {name}')
    check([len(r) if isinstance(r, list) else 0 for r in x['low']] == [i + 1 for i in range(n)], 'shape of a Gram matrix')
    check(all(integer(v) for r in x['low'] for v in r), 'an entry is not an integer')
b = cert['b']
check(has(b, [str(n) for n in range(N0 + 1) if n != 1]) and all(isinstance(L, list) and len(L) == int(n) + 1 for n, L in b.items()),
      'allowances')
check(all(integer(v) and int(v) >= 0 for L in b.values() for v in L), 'an allowance is not an integer >= 0')
b = {int(n): [arb(int(v)) / two for v in L] for n, L in b.items()}

for name, x in blocks.items():
    rows, low = ['T' if a == 'T' else tuple(a) for a in x['basis']], x['low']
    s = [arb(1) if a == 'T' else (F[a[0]] * F[a[1]]).sqrt() for a in rows]
    M = [[arb(int(low[max(i, j)][min(i, j)])) / two / (s[i] * s[j]) for j in range(len(rows))] for i in range(len(rows))]
    if not positive(M):
        refuse(f'Gram matrix t = {name} not positive definite')
    families[int(name)] = (rows, M)
pairs = [(a, c, M[i][j]) for rows, M in families.values() for i, a in enumerate(rows) for j, c in enumerate(rows)
         if a != 'T' and c != 'T']

# (F1)
c1, c2 = (arb(2) / 3).sqrt(), (arb(1) / 3).sqrt()
for n in range(N0 + 1):
    index = [i for i in range(0, n + 1, 2) if not (n % 2 and i == 0)]
    if not index:
        continue
    U = [[arb(0)] * len(index) for _ in range(n + 1)]   # coefficient of r^d rho^(n-d)/sqrt(d!(n-d)!) in P^(n-i) M^i/sqrt((n-i)! i!)
    for col, i in enumerate(index):
        for d in range(n + 1):
            v = arb(0)
            for q in range(max(0, d - i), min(d, n - i) + 1):
                v += math.comb(n - i, q) * c1 ** q * c2 ** (n - i - q) * math.comb(i, d - q) * c2 ** (d - q) * (-c1) ** (i - d + q)
            U[d][col] = v * (F[d] * F[n - d] / (F[n - i] * F[i])).sqrt()
    S = [[arb(0)] * (n + 1) for _ in range(n + 1)]
    if n % 2 == 0:
        w = [(arb(math.comb(n, d)) * (arb(2) / 3) ** d * (arb(1) / 3) ** (n - d)).sqrt() for d in range(n + 1)]
        om = arb(1)
        if lam is not None:
            x = lam ** 2 / 4
            om = 1 - (-x).exp() * sum((x ** i / F[i] for i in range(n + 1)), arb(0))
        for d in range(n + 1):
            for e in range(n + 1):
                S[d][e] += (1 - theta) * om / 2 * w[d] * w[e]
    for a, c, g in pairs:
        if a[1] <= n and c[1] <= n:
            S[a[1]][c[1]] -= g * rotation(a[0], c[0], n - c[1])
    for d, v in enumerate(b.get(n, [])):
        S[d][d] += v
    if n >= 2:                                        # u_1 = 0; if no pivot is certified non-zero (n = 3) the larger space is kept
        piv = max(range(len(index)), key=lambda i: abs(float(U[1][i].mid())))
        if not U[1][piv].contains(0):
            keep = [i for i in range(len(index)) if i != piv]
            U = [[U[d][i] - U[d][piv] * U[1][i] / U[1][piv] for i in keep] for d in range(n + 1)]
            if not keep:
                continue
    Um = arb_mat(U)
    M = Um.transpose() * arb_mat(S) * Um
    size = M.ncols()
    if not positive([[(M[i, j] + M[j, i]) / 2 for j in range(size)] for i in range(size)]):
        refuse(f'four-body block n = {n}')

# (F2)
if lam is None:
    zeta = zeta1 = arb(0)
else:
    zeta, zeta1 = lattice_sum(lambda r: (-r * r / 4).exp(), lam), lattice_sum(lambda r: (-r * r / 2).exp(), lam)
kp, km = 1 + zeta1, 1 - zeta1
images = {}


def image(k, l):
    if lam is None:
        return arb(0)
    k, l = min(k, l), max(k, l)
    if (k, l) not in images:
        if not 2 * lam ** 2 / 3 >= k + l:
            refuse('image bound not decreasing')
        c = [(k + l - 2 * j, (F[k] * F[l]).sqrt() / (F[j] * F[k - j] * F[l - j])) for j in range(k + 1)]

        def f(r):
            beta = c1 * r
            v = (-beta * beta / 2).exp() * sum((q * beta ** p for p, q in c), arb(0))
            return v if v < 1 else arb(1)
        images[k, l] = lattice_sum(f, lam)
    return images[k, l]


k_D, eps = [arb(0)] * (Dm + 1), [arb(0)] * (Dm + 1)
for a, c, g in pairs:
    if a == c:
        k_D[a[1]] += g
    eps[a[1]] += abs(g) * image(a[0], c[0])
rows0, M0 = families[0]
T = rows0.index('T')
for i, a in enumerate(rows0):
    if a != 'T':
        k_D[a[1]] += 2 * M0[T][i]
sum_a = sum((upper_positive_part(k_D[D] + eps[D] - 2 * arb(-0.5) ** D) / poisson(D) for D in range(Dm + 1) if D != 1), arb(0))
for D in range(Dm + 1 + Dm % 2, 200, 2):
    last = arb(2) ** (1 - D) / poisson(D)
    sum_a += last
sum_a += last
sum_b = sum((v / (poisson(d) * poisson(n - d)) for n, L in b.items() for d, v in enumerate(L)), arb(0))
tail = arb(0)
for n in range(N0 + 1, LAST + 1):
    last = arb(0)
    for a, c, g in pairs:
        v = abs(g) * abs(rotation(a[0], c[0], n - c[1], moduli=(n == LAST))) / 2
        last += v * (1 / (poisson(a[1]) * poisson(n - a[1])) + 1 / (poisson(c[1]) * poisson(n - c[1])))
    tail += last
tail += last                                          # the last term uses moduli; from there on the ratio is below 1/2
P_H = arb(1.5) * kp * sum_a + 4 * kp ** 2 * (sum_b + tail)
P_C = arb(1.5) * kp ** 2 / (km * (1 - zeta)) * sum_a + 8 * kp ** 4 / (km ** 2 * (1 - zeta)) * (sum_b + tail)
G_TT = M0[T][T]
Delta = 1 - zeta - G_TT - P_H
f = lambda x: float(x.mid())
print(f'zeta {f(zeta):.2e}  G_TT {f(G_TT):.6f}  price of a {f(1.5 * kp * sum_a):.6f}  price of b, n <= {N0}: {f(4 * kp ** 2 * sum_b):.6f}'
      f'  n > {N0}: {f(4 * kp ** 2 * tail):.6f}')
print(f'P_C {f(P_C):.6f}  theta {f(theta):.6f}  Delta {f(Delta):.6f}')
if not P_C <= theta:
    refuse('P_C exceeds theta')
if not Delta > 0:
    refuse('Delta')
print(f'RESULT C VERIFIED: H^2 >= {int((Delta * 10 ** 5).lower().floor().unique_fmpz()) / 1e5:.5f} H,', 'plane' if lam is None else
      f'every torus with shortest period >= {cert["lam"]} sqrt2 magnetic lengths')
