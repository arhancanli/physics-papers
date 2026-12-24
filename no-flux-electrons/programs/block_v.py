"""Block (V) of the paper in floating point: levels, J_0, alpha, effective attraction, the range of the repulsion with a pair, the role of the site energies.
A test, not part of a proof: the proof for this block is in ../lean (folder Repulsion).  Needs numpy only; a few seconds.   usage: python3 block_v.py
Not one of the 60 pieces of verify_all.sh.  The last line is ALL AS QUOTED only if every number agrees with the one quoted in the paper."""
import sys
import numpy as np
from functools import lru_cache

T = np.zeros((5, 5))
for i, j, x in ((0, 1, 6), (0, 2, -6), (0, 3, 11), (0, 4, -11), (1, 3, -4), (2, 4, 4), (1, 4, 1), (2, 3, -1)):
    T[i, j] = T[j, i] = x
EN = np.array([0., -22, 22, 8, -8])
U = 40.
V = np.array([30., -5, -5, -6, -6])
MIRROR = [0, 2, 1, 4, 3]
OCC = np.array([[m >> i & 1 for i in range(5)] for m in range(32)])
SETS = [[m for m in range(32) if OCC[m].sum() == n] for n in range(6)]


def lower(v):
    """sum_i v_i c_i for ONE kind of spin on the 32 sets of occupied sites"""
    a = np.zeros((32, 32))
    for m in range(32):
        for i in range(5):
            if m >> i & 1:
                a[m ^ (1 << i), m] += v[i] * (-1) ** int(OCC[m, :i].sum())
    return a


C = [lower(np.eye(5)[i]) for i in range(5)]


@lru_cache(None)
def pairs():
    return [[C[i].T @ C[j] for j in range(5)] for i in range(5)]


def hop(t, en):
    q = t + np.diag(en)
    return sum(q[i, j] * pairs()[i][j] for i in range(5) for j in range(5) if q[i, j])


def sector(k, u, a, b):
    """eigenvalues and vectors with a electrons up and b down; a vector is a matrix (up sets, down sets)"""
    A, B = SETS[a], SETS[b]
    ka, kb = k[np.ix_(A, A)], k[np.ix_(B, B)]
    d = u * np.einsum('ai,bi->ab', OCC[A] - .5, OCC[B] - .5).ravel()
    return np.linalg.eigh(np.kron(ka, np.eye(len(B))) + np.kron(np.eye(len(A)), kb) + np.diag(d))


def lowest(t=T, en=EN, u=U):
    k = hop(t, en)
    lev = sorted((e, a + b, a, b) for a in range(6) for b in range(6) for e in sector(k, u, a, b)[0][:3])
    e = [min(x[0] for x in lev if x[1] == n) for n in range(11)]
    pair = {lev[0][2:], lev[1][2:]} == {(2, 2), (3, 3)} and lev[1][0] - lev[0][0] < 1e-6
    gap = lev[2][0] - lev[0][0]
    return lev, e, pair and gap > 1e-6, gap


def double(c, e, d, f):
    return float((np.outer(c, d) / np.add.outer(e, f)).sum())


def coupling(t=T, en=EN, u=U, v=V):
    """J_0 and alpha of (2.3)"""
    k = hop(t, en)
    a = lower(v)
    low = lambda na, x: a[np.ix_(SETS[na - 1], SETS[na])] @ x
    e4, w4 = sector(k, u, 2, 2)
    e6, w6 = sector(k, u, 3, 3)
    fm = w4[:, 0].reshape(10, 10)
    fp = w6[:, 0].reshape(10, 10)
    e5, w5 = sector(k, u, 2, 3)
    e5 = e5 - e6[0]
    x = w5.T @ low(3, fp).ravel()                                             # c_up f_+   (2 up, 3 down)
    y = w5.T @ (fm @ a[np.ix_(SETS[2], SETS[3])]).ravel()                     # adjoint of c_down on f_-   (2, 3)
    rho = x * y                                                              # one of the two orders of the spins; the other is minus this one
    j0 = 2 * 2 * double(rho, e5, rho, e5)
    e3, w3 = sector(k, u, 1, 2)
    e3 = e3 - e4[0]
    z = w3.T @ low(2, fm).ravel()                                            # c_up f_-   (1 up, 2 down)
    xi = np.r_[x * x, -z * z] / 2                                            # m +- xi on f_+, f_-
    e = np.r_[e5, e3]
    return j0, 16 / j0 * double(xi, e, xi, e), fm, fp


bad = 0


def say(name, value, quoted, tol):
    global bad
    ok = abs(value - quoted) <= tol
    bad += not ok
    print(f"{name:66s} {value:13.6f}   quoted {quoted:<10g} {'ok' if ok else 'DIFFERENT'}")


def edge(f, a, b):
    s = f(a)
    for _ in range(40):
        m = (a + b) / 2
        a, b = (m, b) if (f(m) > 0) == (s > 0) else (a, m)
    return a


lev, e, pair, gap = lowest()
print("the two lowest states have 4 and 6 electrons, equal energy, and lie apart from the rest:", pair)
bad += not pair
print("lowest levels for N = 0,...,10 electrons, E_b subtracted:", " ".join("%.4f" % (x - lev[0][0]) for x in e))
say("lowest energy E_b", lev[0][0], -70.95485, 1e-5)
say("gap", gap, 0.10677, 1e-5)
say("E(4) + E(6) - 2 E(5)", e[4] + e[6] - 2 * e[5], -0.2135, 5e-5)
say("the same in units of U", (e[4] + e[6] - 2 * e[5]) / U, -0.0053, 5e-5)
j0, al, fm, fp = coupling()
say("J_0", j0, 26.73, 5e-3)
say("alpha", al, 0.0561, 5e-5)
say("J_0 with coefficient 1 at the site 0, unit: largest hopping (10^-4)", j0 / 30 ** 4 * 11 * 1e4, 3.63, 5e-3)
say("gap, unit: largest hopping", gap / 11, 0.0097, 5e-5)
n4 = (OCC[SETS[2]].T * (fm ** 2).sum(1)).sum(1) + (OCC[SETS[2]].T * (fm ** 2).sum(0)).sum(1)
n6 = (OCC[SETS[3]].T * (fp ** 2).sum(1)).sum(1) + (OCC[SETS[3]].T * (fp ** 2).sum(0)).sum(1)
for i, q in enumerate((0.03, 0.79, 0.79, 0.20, 0.20)):
    say(f"part of the added pair on the site {i}", (n6 - n4)[i], q, 5e-3)
f = lambda u: (lambda r: r[4] - r[5])(lowest(u=u)[1])
say("lower end of the range of U with a pair", edge(f, 39.5, 39.9), 39.635, 5e-4)
say("upper end", edge(f, 40.3, 40.1), 40.287, 5e-4)
g = lambda u: lowest(u=u)[3] - 39 / 500 if lowest(u=u)[2] else -1.
say("gap >= 39/500 from U =", edge(g, 39.8, 40.0), 39.884, 5e-4)
say("gap >= 39/500 up to U =", edge(g, 40.2, 40.0), 40.078, 5e-4)
no = [("other U: " + str(u), dict(u=u)) for u in (10, 20, 30, 38, 39, 39.6, 40.3, 41, 45, 60)]
no += [("no site energies, U = %d" % u, dict(en=0 * EN, u=u)) for u in (10, 20, 40, 60)]
no += [("site energies times %.2f" % x, dict(en=x * EN)) for x in (.9, .99, 1.01, 1.1)]
for name, kw in no:
    r = lowest(**kw)
    s = r[1]
    print(f"no pair, {name:28s} {not r[2]}   E(4) - E(5) = {s[4] - s[5]:.4f}")
    bad += r[2]
for i in (1, 2):
    print(f"site {i} alone, energy with 0, 1, 2 electrons: {U / 4:.0f} {EN[i] - U / 4:.0f} {2 * EN[i] + U / 4:.0f}")
def a1(al):
    """(2.13), by the midpoint rule"""
    j = max(al + np.sqrt(al * al * (2 * m + 1) ** 2 + 12 - m * (m + 1)) for m in (0, 1, 2))
    y = (np.arange(10 ** 6) + .5) / 10 ** 6
    return np.maximum((1 - y) / (1 + np.sqrt(6 / j) * y) - np.sqrt(0.2527310098587 * j), 0).mean()


say("a_E / lambda^2 of Theorem 2.4 divided by 10^-5 (below)", j0 * a1(al) / 2 / 1e-5, 953, 1)
say("a_* >= 0.17 - (1 + 1/4) Y^2 / 0.88 with Y = 0.2519932", .17 - 1.25 * .2519932 ** 2 / .88, 0.0798, 1e-4)
rng = np.random.default_rng(1)
for eps, quoted in ((.0025, 0), (.01, 35)):
    lost = 0
    for _ in range(100):
        r = 1 + rng.uniform(-eps, eps, (5, 5))
        q = np.triu(T + np.diag(EN)) * r
        q = np.triu(q) + np.triu(q, 1).T
        q = (q - q[np.ix_(MIRROR, MIRROR)]) / 2
        lost += not lowest(q - np.diag(np.diag(q)), np.diag(q).copy(), U * (1 + rng.uniform(-eps, eps)))[2]
    print(f"all numbers changed at random by up to {100 * eps:g} per cent, mirror symmetry kept: pair lost in {lost} of 100, quoted {quoted}")
    bad += lost != quoted
print("ALL AS QUOTED" if not bad else f"{bad} DIFFERENT")
sys.exit(bool(bad))
