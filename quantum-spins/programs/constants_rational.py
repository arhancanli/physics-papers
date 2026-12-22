# constants_rational.py: checks the numerical statements of the paper with integers only (standard library).
# Intervals are pairs of integers in units of 2^-240, rounded outwards.  No code is shared with constants_ball.py, and the pair weights, the
# chains, the blocks and the flows are treated by different methods.   Usage: python3 constants_rational.py   (Python 3.10 or later)
import sys
from fractions import Fraction as Fr
from math import comb, isqrt
W = 1 << 240
failed = []


class I:
    __slots__ = ('a', 'b')

    def __init__(self, a, b): self.a, self.b = a, b
    def __add__(self, o): o = mk(o); return I(self.a + o.a, self.b + o.b)
    def __neg__(self): return I(-self.b, -self.a)
    def __sub__(self, o): return self + (-mk(o))

    def __mul__(self, o):
        o = mk(o)
        p = (self.a * o.a, self.a * o.b, self.b * o.a, self.b * o.b)
        return I(min(p) // W, -(-max(p) // W))

    def __truediv__(self, o):
        o = mk(o)
        assert o.a > 0
        return self * I(W * W // o.b, -(-W * W // o.a))
    __radd__, __rmul__ = __add__, __mul__
    lo = property(lambda z: Fr(z.a, W))
    hi = property(lambda z: Fr(z.b, W))


def mk(x):
    if isinstance(x, I): return x
    x = Fr(x)
    return I(x.numerator * W // x.denominator, -(-x.numerator * W // x.denominator))


memo = {}


def expneg(x):                                          # exp(-x), x >= 0 rational
    x = Fr(x)
    if x not in memo:
        y, k = x, 0
        while y > Fr(1, 2): y, k = y / 2, k + 1
        t = r = mk(1)
        for n in range(1, 60):
            t = t * mk(y) * Fr(1, n)
            r = r + (t if n % 2 == 0 else -t)
        r = I(r.a - t.b - 1, r.b + t.b + 1)
        for _ in range(k): r = r * r
        memo[x] = r
    return memo[x]


def say(text, value, ok, control=False):
    print('%-66s %14s  %s' % (text, value if isinstance(value, str) else '%.6g' % float(value), 'CERTIFIED' if ok else 'REFUSED'), flush=True)
    if ok == control: failed.append(text)


# ---- 1. The weight F_{s,e} -------------------------------------------------------------------------------------------
def pair_margin(s, e, Smax=36, extra=26):
    # coefficients of t^N in sum_D F((S+D)/2) F((S-D)/2) cos(D phi), from the Fourier series itself; factor exp(-s (S^2+N^2)/4) taken out
    F = lambda n: 1 / (1 - e) if n == 0 else 1          # Fourier coefficients of F_{s,e}, divided by (1-e) exp(-s n^2/2)
    T = [[1], [0, 1]]
    for n in range(2, Smax + extra + 2):
        T.append([(2 * T[-1][i - 1] if i else 0) - (T[-2][i] if i < len(T[-2]) else 0) for i in range(n + 1)])
    best = None
    for S in range(1, Smax + 1):
        top = S + extra - S % 2
        for N in range(S % 2, S + 1, 2):
            v = mk(0)
            for D in range(N, top + 1, 2):
                k = 1 if D == 0 else 2
                f = F((S + D) // 2) * F((S - D) // 2) if (S - D) % 2 == 0 else 0
                v = v + k * f * T[D][N] * expneg(s * (D * D - N * N) / 4)
            # rest: |coefficients of T_D| <= (5/2)^D and the terms at least halve
            rest = 4 * Fr(5, 2) ** (top + 2) * expneg(s * ((top + 2) ** 2 - N * N) / 4).hi / (1 - e)
            m = (v.lo - rest) / 2 ** N
            best = m if best is None or m < best else best
    return best


def p0(s):
    v = mk(1)
    for n in range(1, 20): v = v + 2 * expneg(s * n * n / 2)
    return I(v.a, v.b + W // 10 ** 60)


# ---- 2. Chains, as polynomials in t = cos x --------------------------------------------------------------------------
def bessel_ratio(k, J):
    out = []
    for j in range(J + 1):
        t = mk(1)
        for i in range(1, j + 1): t = t * (k / 2) * Fr(1, i)
        r = t
        for m in range(1, 90): t = t * (k * k / 4) * Fr(1, m * (m + j)); r = r + t
        out.append(I(r.a, r.b + 2 * t.b + 1))
    return [x / out[0] for x in out]


def chain_ok(s, ks, bound, J=20):
    ks = [Fr(k) for k in ks]
    R = {k: bessel_ratio(k, J + 1) for k in set(ks)}
    c = []
    for j in range(J + 2):
        p = expneg(s * j * j / 2)
        for k in ks: p = p / R[k][j]
        c.append(p)
    ratio = expneg(s * (2 * J + 3) / 2).hi
    for k in ks: ratio *= 1 + 2 * (J + 2) / k
    assert ratio < Fr(1, 4)
    tail = 4 * c[J + 1].b
    slope = sum(2 * j * j * c[j].b for j in range(1, J + 1)) // W + 1 + 16 * (J + 2) ** 2 * c[J + 1].b // W + 1
    target, least, stack = Fr(bound), None, [(-1, 1, 0)]
    while stack:                                         # intervals [u,v]/2^n; |d/dt cos(j arccos t)| <= j^2
        u, v, n = stack.pop()
        t = Fr(u + v, 2 << n)
        T0, T1 = mk(1), mk(t)
        val = mk(1) + 2 * (c[1] * T1)
        for j in range(2, J + 1):
            T0, T1 = T1, 2 * (T1 * t) - T0
            val = val + 2 * (c[j] * T1)
        x = Fr(val.a - tail, W)
        least = x if least is None or x < least else least
        if x - slope * Fr(v - u, 2 << n) < target:
            if x < target or n > 40: return False, x
            stack += [(2 * u, u + v, n + 1), (u + v, 2 * v, n + 1)]
    return True, least


# ---- 3. Blocks.  A family of sets of open sites is one integer with 2^(wh) bits ----------------------------------------
def block(w, h, ports, C):
    n = w * h
    bonds = [(y * w + x, y * w + x + 1) for y in range(h) for x in range(w - 1)] + [(y * w + x, y * w + x + w) for y in range(h - 1) for x in range(w)]
    port = [y * w + x for x, y in ports]
    fam = [0] * 64
    number = 0
    for hub in range(n):
        reach = [(1 << hub, hub, 0)]                    # self-avoiding paths from the hub: (sites, end, bonds used)
        for sites, end, used in reach:
            if used.bit_count() < C:
                for i, (u, v) in enumerate(bonds):
                    z = v if u == end else u if v == end else None
                    if z is not None and not sites >> z & 1: reach.append((sites | 1 << z, z, used | 1 << i))
        states = [((), 1 << hub, 0, 0, 0)]              # chosen paths, sites, bonds with load >= 1, bonds with load 2, served ports
        for p in range(6):
            more = []
            for ch, sites, L1, L2, P in states:
                for st, end, used in reach:
                    if end == port[p] and not used & L2:
                        M2 = L2 | (L1 & used)
                        if all(q.bit_count() + (q & M2).bit_count() <= C for q in ch + (used,)):
                            more.append((ch + (used,), sites | st, L1 | used, M2, P | 1 << p))
            states += more
        number += len(states)
        for ch, sites, L1, L2, P in states: fam[P] |= 1 << sites
    full = (1 << (1 << n)) - 1
    for i in range(n):                                  # a set of ports that is served in U is served in every larger set
        without = full // ((1 << (2 << i)) - 1) * ((1 << (1 << i)) - 1)
        for P in range(64): fam[P] |= (fam[P] & without) << (1 << i)
    fam[0] = full
    size = [1]                                          # size[j] = family of the sets with j elements
    for i in range(n): size = [(size[j] if j <= i else 0) | (size[j - 1] << (1 << i) if j else 0) for j in range(i + 2)]
    parts = [(full, 1)]
    for P in range(1, 64):
        new = []
        for f, key in parts:
            x = f & fam[P]
            if x: new.append((x, key | 1 << P))
            if x != f: new.append((f ^ x, key))
        parts = new
    return n, [(key, [(f & size[n - j]).bit_count() for j in range(n + 1)]) for f, key in parts], number


def coupling(n, table, q, eta):
    """Transport of the law of the open sites (by classes) to the law of six independent failures; the plan is verified at the end."""
    q, eta = Fr(q), Fr(eta)
    D = (q.denominator ** n) * (eta.denominator ** 6)
    law = [int(sum(c * q ** j * (1 - q) ** (n - j) for j, c in enumerate(row)) * D) for key, row in table]
    cap = [int(eta ** G.bit_count() * (1 - eta) ** (6 - G.bit_count()) * D) for G in range(64)]
    assert sum(law) == sum(cap) == D
    ok = [[G for G in range(64) if key >> (63 - G) & 1] for key, row in table]
    plan, left = [{} for _ in table], cap[:]
    at = [set() for _ in range(64)]                     # classes that send mass to G

    def push(c, amount, seen):                          # depth-first search for an augmenting path
        for G in ok[c]:
            if G not in seen and left[G]:
                x = min(amount, left[G]); left[G] -= x; plan[c][G] = plan[c].get(G, 0) + x; at[G].add(c)
                return x
        for G in ok[c]:
            if G in seen: continue
            seen.add(G)
            for c2 in list(at[G]):
                x = push(c2, min(amount, plan[c2][G]), seen)
                if x:
                    plan[c2][G] -= x
                    if not plan[c2][G]: del plan[c2][G]; at[G].discard(c2)
                    plan[c][G] = plan[c].get(G, 0) + x; at[G].add(c)
                    return x
        return 0
    for c in sorted(range(len(table)), key=lambda c: len(ok[c])):
        rest = law[c]
        while rest:
            x = push(c, rest, set())
            if not x: return False
            rest -= x
    assert all(sum(p.values()) == m and set(p) <= set(o) and min(p.values()) >= 0 for p, m, o in zip(plan, law, ok))
    return [sum(p.get(G, 0) for p in plan) for G in range(64)] == cap


# ---- 4. The rows of Theorem 1.1 --------------------------------------------------------------------------------------
def integrals(eps, lam, n=1200):                        # bounds from monotone Riemann sums of exp(-lam u^2)
    def sums(a, m):
        h = (1 - a) / m
        v = [expneg(lam * (a + h * i) ** 2) for i in range(m + 1)]
        return sum(x.lo for x in v[1:]) * h, sum(x.hi for x in v[:-1]) * h
    if lam == 0: return 1 - eps, 1 - eps, Fr(1)
    lo, hi = sums(eps, n)
    return lo, hi, sums(Fr(0), 500)[0]


def row(ratio, K, eps, X, k, holes):
    K, eps, S = Fr(K), Fr(eps), 10 ** X
    lam, a, root = Fr(ratio) * K, 1 - eps ** 2, isqrt(10 ** X)
    logS = X * Fr(2302586, 10 ** 6)                     # upper bound; the lower bound 2.302585 X is used for S >= exp(8K)
    e = Fr(27182818285, 10 ** 10)                       # upper bound of e
    tlo, thi, wlo = integrals(eps, lam)
    share = Fr(1)
    q = 2400 * (Fr(3, 2) * (K + 2) * logS + 13 * lam) / root * e ** (4 * K).__ceil__() / (tlo - Fr(6, root))
    base = X >= 60 and X * Fr(2302585, 10 ** 6) > 8 * K and S > lam ** 4 and a > Fr(1, 20) and K > 5 and q < Fr(1, 2)
    if base: share = (1 + 2 * q + 4 * q * q) * (thi + Fr(6, root)) / (wlo - Fr(6, root))
    c = K * a * (1 - 10 * logS / root)
    return base and c > Fr(k), base and share < Fr(holes), c, share


if __name__ == '__main__':
    s, e = Fr(9, 10), Fr(43, 200)
    v = ((1 - e) * expneg(s / 2)).lo
    say('(1-gamma) exp(-s/2) > 1/2', v, v > Fr(1, 2))
    say('1-gamma > exp(-s)', 1 - e, 1 - e > expneg(s).hi)
    m = pair_margin(s, e)
    say('pair weights, 1 <= S <= 36: least coefficient/(2^N r^(N^2/4)) > 0', m, m > 0)
    for e1, eta, n in (('0.02', '0.0444', 2), ('0.08', '0.0325', 2), ('0.08', '0.0217', 3)):
        d = 1 - (1 - e) / (1 - Fr(e1))
        v = d / ((1 - d) * (Fr(e1) + (1 - Fr(e1)) * p0(s).hi) + d)
        say("gamma_1 = %s: 1-(1-%s)^%d < q_b" % (e1, eta, n), v, v > 1 - (1 - Fr(eta)) ** n)
    v = Fr('0.0325') ** 4 * Fr('0.0217') ** 3
    say('0.0325^4 0.0217^3 > 1e-11', v, v > Fr(1, 10 ** 11))
    for name, k1, mx, tot in (('A', Fr('13.65'), 4, 9), ('B', Fr('10.9'), 2, 7)):
        for n2 in range(mx + 1):
            ok, v = chain_ok(s, [k1] * (tot - 2 * n2) + [k1 / 2] * n2, Fr(-1, 49))
            say("pair %s, chain %d x k, %d x k/2: > -1/49" % (name, tot - 2 * n2, n2), v, ok)
    for ch in (['2.19'], ['3.46', '3.46']):
        ok, v = chain_ok(s, ch, Fr(-2, 23))
        say('pair C, chain %s: > -2/23' % ' '.join(ch), v, ok)
    blockA = block(5, 4, [(4, 2), (3, 3), (1, 3), (0, 2), (0, 0), (3, 0)], 4)
    blockB = block(2, 2, [(1, 0), (1, 1), (0, 1), (0, 0), (0, 0), (1, 0)], 3)
    say('block 5x4, density of closed sites 0.0275, q_1 = 0.0444', '%d classes' % len(blockA[1]), coupling(blockA[0], blockA[1], '0.0275', '0.0444'))
    say('block 2x2, density of closed sites 0.00197, q_1 = 0.0444', '%d classes' % len(blockB[1]), coupling(blockB[0], blockB[1], '0.00197', '0.0444'))
    say('remark: block 5x4, density of closed sites 0.0339', '', coupling(blockA[0], blockA[1], '0.0339', '0.0444'))
    for name, q, sites, k, l, c in (('A', '0.0275', 40, '13.65', 8, 100), ('B', '0.00197', 8, '10.9', 4, 30), ('C', '1e-11', 2, '5.65', 0, 25)):
        v = (1 - Fr(q)) ** sites * bessel_ratio(Fr(k), 1)[1].lo ** l / 24
        say('c_%s > 1/%d' % (name, c), v, v > Fr(1, c))
    rows = (('0', '260', '0.9733', 932, '13.65', '0.0275', 100, 2000), ('0.1', '37', '0.79', 154, '13.65', '0.0275', 100, 300),
            ('1', '16', '0.56', 84, '10.9', '0.00197', 30, 45), ('100', '6', '0.2', 66, '5.65', '1e-11', 25, 27))
    for r, K, eps, X, k, holes, c, C in rows:
        a, b, u, v = row(r, K, eps, X, k, holes)
        say('D/J = %s, K_0 = %s, S_0 = 1e%d: coupling > %s' % (r, K, X, k), u, a)
        say('D/J = %s: share of holes < %s' % (r, holes), v, b)
        say('D/J = %s: k/(K_0 %d) > 1/%d' % (r, c, C), Fr(k) / Fr(K) / c, Fr(k) / Fr(K) / c > Fr(1, C))
    v = 10 ** 19 * 260 ** 4 * Fr(27182818285, 10 ** 10) ** 2080 / 10 ** 932
    say('1e19 260^4 exp(2080) / 1e932 < 1', v, v < 1)
    say('9e4 * 1e-9.5 * 13 < 4e-4', Fr(9 * 13 * 10 ** 4, isqrt(10 ** 19)), Fr(9 * 13 * 10 ** 4, isqrt(10 ** 19)) < Fr(4, 10 ** 4))
    print('RESULT ' + ('all statements CERTIFIED' if not failed else 'FAILED: ' + '; '.join(failed)))
    print('Controls with a wrong input; all must be REFUSED:')
    v = (Fr(78, 100) * expneg(s / 2)).hi
    say('gamma = 0.22: (1-gamma) exp(-s/2) > 1/2', v, v > Fr(1, 2), True)
    v = pair_margin(s, Fr(24, 100), 8)
    say('gamma = 0.24: pair weights nonnegative', v, v > 0, True)
    ok, v = chain_ok(s, [Fr('12.5')] + [Fr('6.25')] * 4, Fr(-1, 49))
    say('k = 12.5: chain of pair A', v, ok, True)
    ok, v = chain_ok(s, ['2.1'], Fr(-2, 23))
    say('k = 2.1: direct bond of pair C', v, ok, True)
    say('block 5x4, density of closed sites 0.035', '', coupling(blockA[0], blockA[1], '0.035', '0.0444'), True)
    say('block 2x2, density of closed sites 0.0022', '', coupling(blockB[0], blockB[1], '0.0022', '0.0444'), True)
    v = row('0', '245', '0.9733', 932, '13.65', '0.0275')
    say('D = 0, K_0 = 245: coupling > 13.65', v[2], v[0], True)
    v = row('1', '16', '0.56', 74, '10.9', '0.00197')
    say('D/J = 1, S_0 = 1e74: share of holes < 0.00197', v[3], v[1], True)
    print('RESULT ' + ('all controls refused' if not failed else 'FAILED: ' + '; '.join(failed)))
    sys.exit(bool(failed))
