"""Program B: second verification of a certificate, written separately from program A.

Interval arithmetic with 60 digits (mpmath) throughout, matrices in the normalisation of the paper, the rotation matrix
by repeated multiplication of polynomials, the spaces V_n from symmetric polynomials in (y,w), Cholesky with intervals.
Usage: python3 -I verify_b.py ../certificate/torus.json
"""
import json
import sys
import traceback
from fractions import Fraction as Q
from math import comb, factorial, floor
from mpmath import iv, mpf

iv.dps = 60
LEAST = 9                                             # the theorem is for lam >= 9; smaller values are refused


class Refused(Exception):
    pass


def need(condition, message):
    if not condition:
        raise Refused(message)


def I(x):
    return iv.mpf(x.numerator) / iv.mpf(x.denominator) if isinstance(x, Q) else iv.mpf(x)


root = iv.sqrt
FAC = [I(factorial(n)) for n in range(320)]


def cholesky(M, name):
    n = len(M)
    L = [[None] * n for _ in range(n)]
    for j in range(n):
        s = M[j][j] - sum((L[j][i] ** 2 for i in range(j)), I(0))
        need(s.a > 0, f'{name}: pivot {j} not positive')
        L[j][j] = root(s)
        for i in range(j + 1, n):
            L[i][j] = (M[i][j] - sum((L[i][m] * L[j][m] for m in range(j)), I(0))) / L[j][j]


def poisson(n):
    """phi_n: the weight of n in the Poisson distribution with mean n"""
    return iv.exp(I(-n)) * I(n) ** n / FAC[n] if n else I(1)


def lattice(h, lam):
    """Upper bound of the sum of a decreasing h(|g|) over the non-zero lattice vectors, shortest vector >= lam."""
    count = lambda r: (2 * r + 1) ** 2 - 1
    total, r, previous = I(0), Q(1), Q(0)
    while r < 7:                                      # shells of width lam/32 up to 7 lam
        now = count(r + Q(1, 32))
        total += h(I(lam * r)) * I(now - previous)
        previous = now
        r += Q(1, 32)
    for m in range(7, 61):                            # then shells of width lam; the rest is below the last term
        last = h(I(lam * m)) * (2 * m + 3) ** 2
        total += last
    return total + 2 * last


def symmetric_space(n):
    """Basis of V_n. Orbit sums y^i w^(n-i) + y^(n-i) w^i with the pair at 0; x_1 = 0 reads c_1 = -(n/3) c_0;
    for odd n the value at y = w = 1 is 0."""
    orbits = [(i, n - i) for i in range(n // 2 + 1)]
    conditions = []
    if n >= 1:
        r = [Q(0)] * len(orbits)
        r[0] += Q(n, 3)
        r[0 if n == 1 else 1] += 1
        conditions.append(r)
    if n % 2:
        conditions.append([Q(1)] * len(orbits))
    solved = {}
    for r in conditions:
        for p, s in solved.items():
            r = [x - r[p] * y for x, y in zip(r, s)]
        support = [i for i, x in enumerate(r) if x]
        if not support:
            continue
        p = support[-1]
        r = [x / r[p] for x in r]
        solved = {q: [x - s[p] * y for x, y in zip(s, r)] for q, s in solved.items()}
        solved[p] = r
    basis = []
    for free in range(len(orbits)):
        if free not in solved:
            v = [Q(0)] * len(orbits)
            v[free] = Q(1)
            for p, s in solved.items():
                v[p] = -s[free]
            basis.append(v)
    out = []
    for v in basis:
        c = [Q(0)] * (n + 1)                          # coefficient of y^i w^(n-i)
        for (i, j), x in zip(orbits, v):
            c[i] += x
            if i != j:
                c[j] += x
        x_d = [Q(0)] * (n + 1)                        # with y = -P, w = -(P+S)/3: powers P^d S^(n-d)
        for i, x in enumerate(c):
            if x:
                for m in range(n - i + 1):
                    x_d[i + m] += x * (-1) ** n * Q(comb(n - i, m), 3 ** (n - i))
        need(n == 0 or x_d[1] == 0, 'x_1')
        out.append((x_d, sum(c)))
    return out


def whole(text, what):
    """The integer that the string denotes, written in the usual way: no sign +, no zeros in front, no spaces."""
    need(isinstance(text, str) and len(text) <= 60, what)
    try:
        n = int(text)
    except ValueError:
        raise Refused(what) from None
    need(str(n) == text, what)
    return n


def fraction(text, what):
    need(isinstance(text, str), what)
    p, bar, q = text.partition('/')
    p, q = whole(p, what), whole(q, what) if bar else 1
    need(p > 0 and q > 0, what)
    return Q(p, q)


def once(pairs):
    table = {}
    for name, value in pairs:
        need(name not in table, 'a name is used twice in one object')
        table[name] = value
    return table


def read(path):
    """The content of the file. Its form is checked completely here; positivity, (F1) and (F2) are checked in main."""
    try:
        with open(path, encoding='utf-8') as file:
            cert = json.load(file, object_pairs_hook=once)
    except (OSError, ValueError, RecursionError):
        raise Refused('the file cannot be read as JSON') from None
    need(isinstance(cert, dict) and sorted(cert) == ['Dt', 'b', 'families', 'lam', 'q', 'theta'], 'entries of the file')
    q, N0 = cert['q'], cert['Dt']
    need(type(q) is int and 0 < q <= 200, 'q')
    need(type(N0) is int and 0 < N0 <= 60, 'N_0')
    lam = None if cert['lam'] is None else fraction(cert['lam'], 'lam is not a positive fraction')
    need(lam is None or lam >= LEAST, f'lam < {LEAST}')
    theta = fraction(cert['theta'], 'theta is not a positive fraction')
    need(theta < 1, 'theta')

    two, families, clusters = 2 ** q, {}, []
    need(isinstance(cert['families'], dict), 'families')
    for name, F in cert['families'].items():
        t = whole(name, 'name of a family')
        need(isinstance(F, dict) and sorted(F) == ['basis', 'low'], 'entries of a family')
        need(isinstance(F['basis'], list) and isinstance(F['low'], list), 'entries of a family')
        rows = []
        for a in F['basis']:
            if a == 'T':
                need(t == 0, 'row not allowed')
                rows.append(('T',))
                continue
            need(isinstance(a, list) and len(a) == 2 and all(type(x) is int for x in a), 'row not allowed')
            need(min(a) >= 0 and a[1] - a[0] == t and a[1] != 1, 'row not allowed')
            rows.append(tuple(a))
            clusters.append(tuple(a))
        need(len(set(rows)) == len(rows), 'repeated row')
        need(all(isinstance(r, list) for r in F['low']) and [len(r) for r in F['low']] == list(range(1, len(rows) + 1)),
             'shape of a Gram matrix')
        families[t] = rows, [[Q(whole(v, 'matrix entry'), two) for v in r] for r in F['low']]
    need(0 in families and ('T',) in families[0][0], 'row T is missing')
    need(clusters, 'no rows')
    K, Dm = max(a[0] for a in clusters), max(a[1] for a in clusters)
    need(K + Dm <= 25, 'k + D is too large for this program')
    need(N0 >= Dm, 'N_0')
    need(sorted(clusters) == [(k, D) for k in range(K + 1) for D in range(Dm + 1) if D != 1], 'rows are missing')

    need(isinstance(cert['b'], dict) and sorted(whole(n, 'allowances') for n in cert['b']) == [0, *range(2, N0 + 1)], 'allowances')
    allow = {}
    for name, L in cert['b'].items():
        n = int(name)
        need(isinstance(L, list) and len(L) == n + 1, 'allowances')
        allow[n] = [Q(whole(v, 'allowances'), two) for v in L]
        need(min(allow[n]) >= 0, 'negative allowance')
    return lam, theta, N0, K, Dm, families, allow


def main(path):
    lam, theta, N0, K, Dm, numbers, allow = read(path)
    families = []
    for t, (rows, low) in numbers.items():
        s = [I(1) if len(a) == 1 else root(FAC[a[0]] * FAC[a[1]]) for a in rows]
        M = [[None] * len(rows) for _ in rows]
        for i, r in enumerate(low):
            for j, v in enumerate(r):
                M[i][j] = M[j][i] = I(v) / (s[i] * s[j])
        cholesky(M, f'Gram matrix t = {t}')
        families.append((rows, M))

    # rotation: power[k, e] = coefficients of X^m Y^(k+e-m) in (cX + sY)^k (sX - cY)^e, c = 1/3, s = sqrt8/3
    c, s = I(1) / 3, root(I(8)) / 3
    power, row = {}, [I(1)]
    for e in range(N0 + 1):
        if e:
            row = [(row[m - 1] * s if m else I(0)) - (row[m] * c if m < len(row) else I(0)) for m in range(len(row) + 1)]
        cur = power[0, e] = row
        for k in range(1, K + 1):
            cur = power[k, e] = [(cur[m - 1] * c if m else I(0)) + (cur[m] * s if m < len(cur) else I(0)) for m in range(len(cur) + 1)]

    def rotation(k, l, e2):
        e = l + e2 - k
        return power[l, e2][k] * root(FAC[k] * FAC[e] / (FAC[l] * FAC[e2])) if e >= 0 else None

    if lam is None:
        zeta, kp, km = I(0), I(1), I(1)
    else:
        zeta = lattice(lambda r: iv.exp(-r * r / 4), lam)
        zeta1 = lattice(lambda r: iv.exp(-r * r / 2), lam)
        kp, km = 1 + zeta1, 1 - zeta1
    memo = {}

    def image(k, l):
        if lam is None:
            return I(0)
        key = (max(k, l), min(k, l))
        if key not in memo:
            need(2 * lam * lam / 3 >= k + l, 'image bound not monotone')

            def h(r):
                square = 2 * r * r / 3
                beta = root(square)
                v = sum((beta ** (k + l - 2 * j) / (FAC[j] * FAC[k - j] * FAC[l - j]) for j in range(key[1] + 1)), I(0))
                v = v * root(FAC[k] * FAC[l]) * iv.exp(-square / 2)
                return v if v.b < 1 else I(1)
            memo[key] = lattice(h, lam)
        return memo[key]

    # three-body numbers k_D + eps_D - 2(-1/2)^D
    three = {D: I(-2) * I(Q(-1, 2)) ** D for D in range(Dm + 1)}
    for rows, M in families:
        for i, a in enumerate(rows):
            if len(a) == 1:
                G_TT = M[i][i]
                for j, d in enumerate(rows):
                    if len(d) == 2:
                        need(d[0] == d[1], 'row next to T')
                        three[d[1]] += 2 * M[i][j]
                continue
            three[a[1]] += M[i][i]
            for j, d in enumerate(rows):
                if len(d) == 2:
                    three[a[1]] += abs(M[i][j]) * image(a[0], d[0])
    sum_a = sum((I(v.b) / poisson(D) for D, v in three.items() if D != 1 and v.b > 0), I(0))
    for D in range(Dm + 1, Dm + 120):
        if D % 2:
            last = I(2) * I(Q(1, 2)) ** D / poisson(D)
            sum_a += last
    sum_a += last

    # four-body blocks
    for n in range(N0 + 1):
        vectors, contact = [], []
        for x_d, at_contact in symmetric_space(n):
            u = [root(I(12) * FAC[d] * FAC[n - d] * I(Q(3, 2)) ** d * I(12) ** (n - d)) * I(x_d[d]) for d in range(n + 1)]
            norm = root(sum((x * x for x in u), I(0)) / 2)
            vectors.append([x / norm for x in u])
            contact.append(I(at_contact) / norm)
        if not vectors:
            continue
        A = [[I(0)] * (n + 1) for _ in range(n + 1)]
        for rows, M in families:
            for i, a in enumerate(rows):
                for j, d in enumerate(rows):
                    if len(a) == 2 and len(d) == 2 and a[1] <= n and d[1] <= n:
                        r = rotation(a[0], d[0], n - d[1])
                        if r is not None:
                            A[a[1]][d[1]] -= M[i][j] * r
        for d, v in enumerate(allow.get(n, [])):
            A[d][d] += I(v)
        weight = I(1)
        if lam is not None:
            x = I(lam * lam / 4)
            weight = 1 - iv.exp(-x) * sum((x ** j / FAC[j] for j in range(n + 1)), I(0))
        AU = [[sum((A[d][x] * u[x] for x in range(n + 1)), I(0)) for d in range(n + 1)] for u in vectors]
        size = len(vectors)
        B = [[sum((vectors[i][d] * AU[j][d] for d in range(n + 1)), I(0)) for j in range(size)] for i in range(size)]
        for i in range(size):
            for j in range(i + 1):
                v = (B[i][j] + B[j][i]) / 2
                if n % 2 == 0:                        # (1/2) <gamma,u>^2 = 6 n! times the square of the value at y = w
                    v += I(1 - theta) * weight * 6 * FAC[n] * contact[i] * contact[j]
                B[i][j] = B[j][i] = v
        cholesky(B, f'four-body block n = {n}')

    sum_b = sum((I(v) / (poisson(d) * poisson(n - d)) for n, L in allow.items() for d, v in enumerate(L) if v), I(0))
    n_end = max(210, 12 * (K + Dm) + 7)
    po = [poisson(n) for n in range(n_end + 1)]
    p3 = [I(3) ** n for n in range(n_end + 2 * K + 3)]
    s8 = [root(I(8)) ** n for n in range(2 * K + 1)]
    tail = I(0)
    for rows, M in families:
        for i, a in enumerate(rows):
            for j, d in enumerate(rows):
                if len(a) == 1 or len(d) == 1:
                    continue
                k, l = a[0], d[0]
                g = abs(M[i][j]) * root(FAC[k] * FAC[l])
                terms = [(q, s8[k + l - 2 * q] / (FAC[q] * FAC[k - q] * FAC[l - q])) for q in range(min(k, l) + 1)]
                for n in range(N0 + 1, n_end + 1):
                    e, e2 = n - a[1], n - d[1]
                    total = sum((w / (p3[l + e2] * FAC[e2 - k + q]) for q, w in terms if e2 - k + q >= 0), I(0))
                    last = g * total * root(FAC[e] * FAC[e2]) * (1 / (po[a[1]] * po[e]) + 1 / (po[d[1]] * po[e2])) / 2
                    tail += last
                tail += last                          # the ratio of consecutive terms is below 1/2 from here on
    price_a, price_b = I(Q(3, 2)) * sum_a, sum_b + tail
    P_H = kp * price_a + 4 * kp ** 2 * price_b
    P_C = kp ** 2 / (km * (1 - zeta)) * price_a + 8 * kp ** 4 / (km ** 2 * (1 - zeta)) * price_b
    Delta = 1 - zeta - G_TT - P_H
    f = lambda x: float(x.mid)
    print(f'k <= {K}, D <= {Dm}, blocks n <= {N0}; zeta {f(zeta):.2e}  G_TT {f(G_TT):.6f}  P_H {f(P_H):.6f}')
    print(f'P_C {f(P_C):.6f}  theta {float(theta):.6f}  Delta {f(Delta):.6f}')
    need(P_C.b <= I(theta).a, 'P_C exceeds theta')
    need(Delta.a > 0, 'Delta')
    print(f'RESULT B VERIFIED: H^2 >= {floor(mpf(Delta.a) * 10 ** 5) / 1e5:.5f} H,', 'plane' if lam is None else
          f'every torus with shortest period >= {lam} sqrt2 magnetic lengths')


try:
    main(sys.argv[1])
except Refused as reason:
    print('RESULT B REFUSED:', reason)
    sys.exit(1)
except Exception as error:                            # any other error is a refusal, too
    traceback.print_exc()
    print('RESULT B REFUSED: unexpected', type(error).__name__)
    sys.exit(1)
