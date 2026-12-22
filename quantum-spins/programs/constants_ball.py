# constants_ball.py: checks the numerical statements of the paper with ball arithmetic (python-flint) and exact integers.
# Usage: python3 constants_ball.py      (needs python-flint and numpy; about ten seconds)
import math, sys
from collections import deque
import numpy as np
from flint import arb, ctx
ctx.prec = 256
A = lambda x: arb(str(x))
E = arb(1).exp()
failed = []


def say(text, value, ok, control=False):
    v = value if isinstance(value, str) else value.str(6, radius=False)
    print('%-66s %14s  %s' % (text, v, ('CERTIFIED' if ok else 'REFUSED')))
    if ok == control:
        failed.append(text)


def pos(x):
    return bool(x > 0)


# ---- 1. The weight F_{s,e} = e + (1-e) p_s ---------------------------------------------------------------------------
def p0(s):                                              # p_s(0) by the Gaussian form; the terms n >= 9 are below 1e-60
    return (2 * arb.pi() / s).sqrt() * (1 + 2 * sum((-2 * arb.pi() ** 2 * n * n / s).exp() for n in range(1, 9))) + arb(0, 1e-60)


def lammers(s, e):
    return (1 - e) * (-s / 2).exp() - arb(1) / 2, (1 - e) - (-s).exp()


def theta_series(r, parity, m, N=80):                   # coefficients of t^(2i) resp. t^(2i+1), i <= m, in Jacobi's product
    c = [arb(1)] + [arb(0)] * m
    for n in range(1, N + 1):
        x = r ** (2 * n - 1 + parity)
        c = [((1 - x) ** 2 * c[i] + (4 * x * c[i - 1] if i else 0)) * (1 - r ** (2 * n)) for i in range(m + 1)]
    rest = 1 - 6 * r ** (2 * N) / (1 - r)               # lower bound for the omitted factors, which only raise the other terms
    return [x * rest * (2 * r.root(4) if parity else 1) for x in c]


def chebyshev(S):
    a, b = [1], [0, 1]
    for _ in range(S - 1):
        a, b = b, [(2 * b[i - 1] if i else 0) - (a[i] if i < len(a) else 0) for i in range(len(b) + 1)]
    return b


def pair_margin(s, e, Smax=40):                         # least relative margin of the coefficients of P_S, 1 <= S <= Smax
    r, lam = (-s).exp(), e / (1 - e)
    F = [theta_series(r, 0, Smax // 2), theta_series(r, 1, Smax // 2)]
    best = None
    for S in range(1, Smax + 1):
        for N, cN in enumerate(chebyshev(S)):
            if cN < 0:
                m = ((F[S % 2][N // 2] + 2 * lam * (-s * S * S / 4).exp() * cN) / F[S % 2][N // 2]).lower()
                best = m if best is None or m < best else best
    return arb(best)


def e_quenched(s, etot, e1):
    e = 1 - (1 - etot) / (1 - e1)
    return e / ((1 - e) * (e1 + (1 - e1) * p0(s)) + e)


# ---- 2. Chains: 1 + 2 sum_j exp(-s j^2/2) cos(jx)/w(j) >= -e1/(1-e1) ---------------------------------------------------
def chain_min(s, couplings, J=30, grid=400):
    r = {}
    for k in set(couplings):
        I = [A(k).bessel_i(arb(j)) for j in range(J + 2)]
        r[k] = [x / I[0] for x in I]
    c = []
    for j in range(J + 2):
        w = arb(1)
        for k in couplings:
            w *= r[k][j]
        c.append((-s * j * j / 2).exp() / w)
    ratio = (-s * (2 * J + 3) / 2).exp()                # I_j/I_(j+1) <= 1 + 2(j+1)/k; beyond J the terms at least halve
    for k in couplings:
        ratio *= 1 + 2 * (J + 2) / A(k)
    assert pos(arb(1) / 4 - ratio)
    tail, h = 4 * c[J + 1], arb.pi() / grid
    curv = 2 * sum(j * j * c[j] for j in range(1, J + 1)) + 16 * (J + 2) ** 2 * c[J + 1]
    lo = min((1 + 2 * sum(c[j] * (j * i * h).cos() for j in range(1, J + 1))).lower() for i in range(grid + 1))
    return arb(lo) - tail - curv * h * h / 8


# ---- 3. Blocks: coupling of the closed sites with six independent failures ---------------------------------------------
def served_sets(w, h, ports, C):
    """val[U] (U = set of open sites) has bit P set if the set P of ports can be served inside U."""
    n = w * h
    nb = {v: [u for u in (v - w, v + w) if 0 <= u < n] + [v + d for d in (-1, 1) if 0 <= v % w + d < w] for v in range(n)}
    target = [y * w + x for x, y in ports]
    val = np.zeros(1 << n, dtype=np.uint64)
    systems = 0
    for hub in range(n):
        paths = [[] for _ in ports]

        def walk(v, sites, bonds):
            for p, t in enumerate(target):
                if t == v:
                    paths[p].append((sites, tuple(bonds)))
            if len(bonds) < C:
                for u in nb[v]:
                    if not sites >> u & 1:
                        walk(u, sites | 1 << u, bonds + [(min(u, v), max(u, v))])
        walk(hub, 1 << hub, [])
        load, chosen = {}, []

        def extend(p, sites, P):
            nonlocal systems
            if p == 6:
                val[sites] |= np.uint64(1 << P)
                systems += 1
                return
            extend(p + 1, sites, P)
            for st, bo in paths[p]:
                for b in bo:
                    load[b] = load.get(b, 0) + 1
                chosen.append(bo)
                if all(load[b] <= 2 for b in bo) and all(sum(load[b] for b in q) <= C for q in chosen):
                    extend(p + 1, sites | st, P | 1 << p)
                chosen.pop()
                for b in bo:
                    load[b] -= 1
        extend(0, 1 << hub, 0)
    val |= np.uint64(1)                                 # the empty set of ports needs no hub
    idx = np.arange(1 << n)
    for i in range(n):
        up = idx[(idx >> i & 1) == 1]
        val[up] |= val[up ^ (1 << i)]
    return n, val, systems


def dominated(n, val, q, eta, den=10 ** 5):
    """Exact integer flow: classes of U -> sets G of failed ports, allowed if the complement of G can be served in U."""
    Q, H = round(q * den), round(eta * den)
    assert abs(Q - q * den) < 1e-6 and abs(H - eta * den) < 1e-6
    size = np.zeros(1 << n, dtype=np.int64)
    for i in range(n):
        size += (np.arange(1 << n) >> i) & 1
    keys, inv = np.unique(val, return_inverse=True)
    counts = np.zeros((len(keys), n + 1), dtype=np.int64)
    np.add.at(counts, (inv, n - size), 1)
    m = max(n, 6)
    supply = [sum(int(c) * Q ** j * (den - Q) ** (n - j) for j, c in enumerate(row) if c) * den ** (m - n) for row in counts]
    cap = [H ** bin(G).count('1') * (den - H) ** (6 - bin(G).count('1')) * den ** (m - 6) for G in range(64)]
    assert sum(supply) == sum(cap) == den ** m
    allowed = [[G for G in range(64) if int(k) >> (63 ^ G) & 1] for k in keys]
    flow = [dict() for _ in range(64)]                  # flow[G][class]
    left, rest = cap[:], supply[:]
    while True:                                         # layered search from all classes with supply left
        dist_c, dist_g, dq = {}, {}, deque()
        for c, x in enumerate(rest):
            if x:
                dist_c[c] = None
                dq.append(('c', c))
        end = None
        while dq:
            t, v = dq.popleft()
            if t == 'c':
                for G in allowed[v]:
                    if G not in dist_g:
                        dist_g[G] = v
                        dq.append(('g', G))
            else:
                if left[v]:
                    end = v
                    break
                for c, f in flow[v].items():
                    if f and c not in dist_c:
                        dist_c[c] = v
                        dq.append(('c', c))
        if end is None:
            break
        path, G = [], end
        while G is not None:
            c = dist_g[G]
            path.append((c, G))
            G = dist_c[c]
        amount = min(left[end], rest[path[-1][0]], *[flow[path[i + 1][1]][path[i][0]] for i in range(len(path) - 1)])
        for i, (c, G) in enumerate(path):
            flow[G][c] = flow[G].get(c, 0) + amount
            if i + 1 < len(path):
                flow[path[i + 1][1]][c] -= amount
        left[end] -= amount
        rest[path[-1][0]] -= amount
    return sum(rest) == 0


# ---- 4. The rows of Theorem 1.1 ---------------------------------------------------------------------------------------
def integrals(eps, lam):                                # t = int_eps^1, w = int_0^1 of exp(-lam u^2)
    if bool(lam == 0):
        return 1 - eps, arb(1)
    r = lam.sqrt()
    c = arb.pi().sqrt() / (2 * r)
    return c * ((eps * r).erfc() - r.erfc()), c * r.erf()


def row(ratio, K, eps, X, k, holes):                    # the conditions (6.1) and (8.3) at S = 10^X
    K, eps, S = A(K), A(eps), arb(10) ** X
    lam, a = A(ratio) * K, 1 - eps ** 2
    t, w = integrals(eps, lam)
    root = S.sqrt()
    coupling = K * a * (1 - 10 * S.log() / root)
    err = (A('1.5') * (K + 2) * S.log() + 13 * lam) / root
    q = 2400 * err * (4 * K).exp() / (t - 6 / root)
    share = (2 * q).exp() * (t + 6 / root) / (w - 6 / root)
    base = pos(S - arb(10) ** 60) and pos(S.log() - 8 * K) and pos(S - lam ** 4) and pos(a - arb(1) / 20) and pos(K - 5) and pos(arb(1) / 2 - q)
    return base and pos(coupling - A(k)), base and pos(A(holes) - share), coupling, share


if __name__ == '__main__':
    s, e = A('0.9'), A('0.215')
    x, y = lammers(s, e)
    say('(1-gamma) exp(-s/2) > 1/2', x + arb(1) / 2, pos(x))
    say('1-gamma > exp(-s)', 1 - e, pos(y))
    m = pair_margin(s, e)
    say('pair weights, 1 <= S <= 40: least relative margin > 0', m, pos(m))
    for e1, eta, n in (('0.02', '0.0444', 2), ('0.08', '0.0325', 2), ('0.08', '0.0217', 3)):
        v = e_quenched(s, e, A(e1))
        say("gamma_1 = %s: 1-(1-%s)^%d < q_b" % (e1, eta, n), v, pos(v - 1 + (1 - A(eta)) ** n))
    v = A('0.0325') ** 4 * A('0.0217') ** 3
    say('0.0325^4 0.0217^3 > 1e-11', v, pos(v - A('1e-11')))
    chains = {'A': ('13.65', '6.825', 4, 9), 'B': ('10.9', '5.45', 2, 7)}
    for name, (k1, k2, mx, tot) in chains.items():
        for n2 in range(mx + 1):
            v = chain_min(s, [k1] * (tot - 2 * n2) + [k2] * n2)
            say("pair %s, chain %d x k, %d x k/2: minimum > -1/49" % (name, tot - 2 * n2, n2), v, pos(v + arb(1) / 49))
    for ch in (['2.19'], ['3.46', '3.46']):
        v = chain_min(s, ch)
        say('pair C, chain %s: minimum > -2/23' % ' '.join(ch), v, pos(v + arb(2) / 23))
    blockA = served_sets(5, 4, [(4, 2), (3, 3), (1, 3), (0, 2), (0, 0), (3, 0)], 4)
    blockB = served_sets(2, 2, [(1, 0), (1, 1), (0, 1), (0, 0), (0, 0), (1, 0)], 3)
    say('block 5x4, density of closed sites 0.0275, q_1 = 0.0444', '%d systems' % blockA[2], dominated(blockA[0], blockA[1], .0275, .0444))
    say('block 2x2, density of closed sites 0.00197, q_1 = 0.0444', '%d systems' % blockB[2], dominated(blockB[0], blockB[1], .00197, .0444))
    say('remark: block 5x4, density of closed sites 0.0339', '', dominated(blockA[0], blockA[1], .0339, .0444))
    for name, q, sites, k, l, c in (('A', '0.0275', 40, '13.65', 8, 100), ('B', '0.00197', 8, '10.9', 4, 30), ('C', '1e-11', 2, '5.65', 0, 25)):
        v = (1 - A(q)) ** sites * (A(k).bessel_i(arb(1)) / A(k).bessel_i(arb(0))) ** l / 24
        say('c_%s > 1/%d' % (name, c), v, pos(v - arb(1) / c))
    rows = ((0, '260', '0.9733', 932, '13.65', '0.0275', 100, 2000), ('0.1', '37', '0.79', 154, '13.65', '0.0275', 100, 300),
            (1, '16', '0.56', 84, '10.9', '0.00197', 30, 45), (100, '6', '0.2', 66, '5.65', '1e-11', 25, 27))
    for r, K, eps, X, k, holes, c, C in rows:
        a, b, u, v = row(r, K, eps, X, k, holes)
        say('D/J = %s, K_0 = %s, S_0 = 1e%d: coupling > %s' % (r, K, X, k), u, a)
        say('D/J = %s: share of holes < %s' % (r, holes), v, b)
        v = A(k) / A(K) / c
        say('D/J = %s: k/(K_0 %d) > 1/%d' % (r, c, C), v, pos(v - arb(1) / C))
    v = 19 + (4 * arb(260).log() + 2080) / arb(10).log()
    say('log10 of 1e19 260^4 exp(2080) < 932', v, pos(932 - v))
    v = 9 * arb(10) ** 4 / arb(10) ** A('9.5') * 13
    say('9e4 * 1e-9.5 * 13 < 4e-4', v, pos(A('4e-4') - v))
    print('RESULT ' + ('all statements CERTIFIED' if not failed else 'FAILED: ' + '; '.join(failed)))
    print('Controls with a wrong input; all must be REFUSED:')
    say('gamma = 0.22: (1-gamma) exp(-s/2) > 1/2', lammers(s, A('0.22'))[0] + arb(1) / 2, pos(lammers(s, A('0.22'))[0]), True)
    v = pair_margin(s, A('0.24'))
    say('gamma = 0.24: pair weights nonnegative', v, pos(v), True)
    v = chain_min(s, ['12.5'] + ['6.25'] * 4)
    say('k = 12.5: chain of pair A', v, pos(v + arb(1) / 49), True)
    v = chain_min(s, ['2.1'])
    say('k = 2.1: direct bond of pair C', v, pos(v + arb(2) / 23), True)
    say('block 5x4, density of closed sites 0.035', '', dominated(blockA[0], blockA[1], .035, .0444), True)
    say('block 2x2, density of closed sites 0.0022', '', dominated(blockB[0], blockB[1], .0022, .0444), True)
    v = row(0, '245', '0.9733', 932, '13.65', '0.0275')
    say('D = 0, K_0 = 245: coupling > 13.65', v[2], v[0], True)
    v = row(1, '16', '0.56', 74, '10.9', '0.00197')
    say('D/J = 1, S_0 = 1e74: share of holes < 0.00197', v[3], v[1], True)
    print('RESULT ' + ('all controls refused' if not failed else 'FAILED: ' + '; '.join(failed)))
    sys.exit(bool(failed))
