"""Condensate for all 0 < T <= T_0 (Theorem 1.3, first half): second program, double precision, vectorised.

usage: python3 condensate_cells.py [control]
Independent of condensate_ball.py: the law of eps comes from cells of the Brillouin zone (three nested grids), the cap is
evaluated from the formula with coth, sums are matrix products. Every accepted inequality must hold with the slack 1e-7.
"""
import json, os, sys
from fractions import Fraction
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); SLACK = 1e-7


def coordinate(t):
    return 4 * np.sin(t / 2) ** 2


def law(n=960, levels=3, bins=6000):
    """masses of the zone cells, once placed at a lower bound of eps in the cell, once at an upper bound"""
    c = np.pi / 4 ** levels; emin = coordinate(c) * (1 - 1e-9); lg = np.log(12.001 / emin)
    low = np.zeros(bins + 1); high = np.zeros(bins + 1)
    for l in range(levels):
        h = np.pi / 4 ** l / n; f0 = coordinate(h * np.arange(n)); f1 = coordinate(h * np.arange(1, n + 1))
        mult0 = np.tri(n) * 6; mult0[np.arange(n), np.arange(n)] = 3
        for a in range(n // 4, n):                                   # largest index a, the other two <= a, with multiplicities
            mult = mult0[:a + 1, :a + 1].copy(); mult[a, :] = 3; mult[a, a] = 1
            for f, acc in ((f0, low), (f1, high)):
                e = f[a] + f[:a + 1, None] + f[None, :a + 1]
                acc += np.bincount((np.log(e / emin) / lg * bins).astype(np.int64).ravel(), mult.ravel(), bins + 1) * (h / np.pi) ** 3
    edge = emin * np.exp(lg * np.arange(bins + 2) / bins); vol = (c / np.pi) ** 3
    assert abs(low.sum() + vol - 1) < 1e-10 and abs(high.sum() + vol - 1) < 1e-10
    sg = (np.sin(3 ** .5 * c / 2) / (3 ** .5 * c / 2)) ** 2; ball = c * (6 / np.pi) ** (1 / 3)    # ball with the volume of the cube
    i, j = low > 0, high > 0
    return (edge[:-1][i] * (1 - 1e-12), low[i], edge[1:][j] * (1 + 1e-12), high[j], vol,
            4 * np.pi * ball / (2 * np.pi) ** 3 / sg, 2 * np.pi * ball ** 2 / (2 * np.pi) ** 3 / sg ** .5)


L, WL, H, WH, N0, J1, JH = law()


def ent(a):
    return (1 + a) * np.log1p(a) - np.where(a > 0, a * np.log(np.where(a > 0, a, 1.)), 0.)


def bose(x):
    return 1 / np.expm1(np.minimum(x, 650.))


def cell_T(rho, U, c):
    """least margin of a temperature cell divided by rho; negative if a requirement is violated"""
    s, nu = c['s'], c['nu']; Ta, Tb = c['T']; r = rho * (1 - s); Tm = (Ta + Tb) / 2 if Ta > 0 else .7 * Tb
    if Tb * J1 + WL @ bose(L / Tb) > r - SLACK:
        return -1.
    bl, bh, b0 = bose((L + nu) / Tm), bose((H + nu) / Tm), 1 / np.expm1(nu / Tm); rb = N0 * b0 + WL @ bl
    if rb >= rho - SLACK:
        return -1.
    jens = max(rho * (rho - 1), 0); base = WH @ (H * bh - Tm * ent(bh)); inter = U / 2 * (2 * rho ** 2 - (rho - rb) ** 2 - jens)
    F = [base + (Tm - Ta) * (N0 * ent(b0) + WL @ ent(bl)) + inter, base - (Tb - Tm) * (WH @ ent(bh)) + inter]
    x0 = 2 * U * rho ** 2 - U * jens; rows = []; last = 0.
    for gc in c['g_cells']:
        g1, g2 = gc['g']; eta, xi = gc['eta'], gc['xi']
        if g1 != last or eta < 0 or xi < 0:
            return -1.
        last = g2; elo, ehi = 6 * rho * (1 - g2), 6 * rho * (1 - g1)
        top = 2 * U * rho - U * max(rho - 1, 0) + ((xi - 1) * (ehi if xi >= 1 else elo) + eta * Tb * r + Tb * np.exp(-eta) * (N0 + WL @ np.exp(-xi * L / Tb))) / rho
        if top < -SLACK:
            continue
        cells = gc['M_cells']; ends = [m['M'] for m in cells]
        if not cells or ends[0][0] != 0 or any(p[1] != q[0] for p, q in zip(ends, ends[1:])) or ends[-1][1] < min(top, x0 / (s * rho)) + 1e-9:
            return -1.
        rows += [(elo, ehi, g2, m['M'][0], m['M'][1], m['lam'], m['alpha'], m['omega']) for m in cells]
    if last != 1:
        return -1.
    elo, ehi, g2, M1, M2, lam, al, om = np.array(rows, float).T
    if np.any(lam + om < 0) or not set(lam) <= {0., 1.}:
        return -1.
    th = rho * np.maximum(g2 - s, 1e-12); x = np.maximum(x0 - s * rho * M1, 1e-12); M = M2[:, None]; cc = al[:, None] + (lam + om)[:, None] * L
    ke = 1 + (th * x)[:, None] / (s * rho * (np.outer(th, L) + x[:, None]))                       # eps * kappa
    cap = np.maximum(.5 * (np.sqrt(ke * (1 + M / L)) / np.tanh(np.sqrt(L * (L + M) / ke) / (2 * Tb)) - 1), 0) * (1 + 1e-12)
    top = (1 + th / (s * rho))[:, None]; BI = (Tb * top * J1 + .5 * np.sqrt(top) * (N0 + np.sqrt(M) * JH))[:, 0]
    val = []
    for T, FF in zip((Ta, Tb), F):
        with np.errstate(all='ignore'):
            full = cc * cap - lam[:, None] * T * ent(cap)
            if T > 0:
                free = np.where(cc > 0, bose(np.maximum(cc, 1e-300) / T), np.inf)
                inner = np.where((lam[:, None] == 1) & (free < cap), -T * np.log1p(np.where(free < cap, free, 0)), full)
                ph = np.where(lam[:, None] == 0, np.minimum(0, cc * cap), inner)
            else:
                ph = np.minimum(0, cc * cap)
        org = -np.maximum(-al, 0) * BI - lam * T * N0 * (1 + np.log1p(BI / N0))
        val.append(ph @ WL + org - al * r - np.maximum(om * elo, om * ehi) - lam * FF)
    return float(np.minimum(*val).min()) / rho


if __name__ == '__main__':
    control = 'control' in sys.argv; bad = wrong = n = 0
    if not control:
        print('law of eps: %d cells, integral of 1/eps in [%.4f, %.4f]' % (L.size, WH @ (1 / H), WL @ (1 / L) + J1))
    for l in open(os.path.join(HERE, 'cases.txt')):
        if l[0] == '#':
            continue
        n += 1; rh, Us, sstar, T0, _, _, name = l.split(); cert = json.load(open(os.path.join(HERE, 'certificates', name)))
        cs = cert['cells']; rho, U = float(rh), float(Us)
        if control:
            for txt, v in (('U raised by 25% + 0.02', cell_T(rho, 1.25 * U + .02, cs[0])), ('s halved', cell_T(rho, U, dict(cs[0], s=cs[0]['s'] / 2))),
                           ('T_0 raised by 30%', cell_T(rho, U, dict(cs[0], T=[cs[0]['T'][0], 1.3 * cs[0]['T'][1]])))):
                wrong += v > SLACK; print('rho=%s U=%s, %s: %s' % (rh, Us, txt, 'ACCEPTED' if v > SLACK else 'not proved'))
            continue
        chain = (cert['rho'], cert['U'], cert['T0']) == (rh, Us, T0) and Fraction(cs[0]['T'][1]) >= Fraction(T0) and cs[-1]['T'][0] == 0 \
            and all(p['T'][0] == q['T'][1] for p, q in zip(cs, cs[1:])) and min(Fraction(c['s']) for c in cs) >= Fraction(sstar)
        w = min(cell_T(rho, U, c) for c in cs); ok = chain and w > SLACK; bad += not ok
        print('rho=%-5s U=%-6s a condensate fraction above %s for 0 < T <= %-7s %s; margin/rho %.4f' % (rh, Us, sstar, T0, 'accepted' if ok else 'NOT ACCEPTED', w))
    if control:
        print('REFUSED: none of the changed statements is accepted' if not wrong else 'ACCEPTED %d changed statements' % wrong); sys.exit(0 if wrong else 1)
    print('RESULT %d of %d rows accepted' % (n - bad, n)); sys.exit(1 if bad else 0)
