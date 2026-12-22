"""Condensate for all 0 < T <= T_0 (Theorem 1.3, first half): checks the certificates of cases.txt in ball arithmetic (Arb).

usage: python3 condensate_ball.py [control] [part i/n]
Law of eps = X1+X2+X3, X = 4 sin^2(q/2): exact distribution function of X (arcsine law) on a grid, exact convolution.
Everything after the certificate is read is computed with balls; a comparison counts only if it is certain.
"""
import json, os, sys
from fractions import Fraction
from flint import arb, arb_poly, ctx
ctx.prec = 64
HERE = os.path.dirname(os.path.abspath(__file__))
pi = arb.pi()
# --- law of eps -------------------------------------------------------------------------------------------------
K = 32768; STEP = 4.0 / K                                            # grid of one coordinate, exact in binary
_F = [2 / pi * (arb(k) / K).sqrt().asin() for k in range(K + 1)]     # P(X < 4k/K)
_P = arb_poly([_F[k + 1] - _F[k] for k in range(K)])
_P3 = _P * _P * _P                                                   # mass P3[k] lies in k*STEP <= eps <= (k+3)*STEP
P3 = [_P3[k] for k in range(3 * K - 2)]
K0 = 24; E0 = (K0 + 3) * STEP                                        # the bins below K0 lie in the origin region {eps < E0}
LO, HI, W = [], [], []                                               # lower and upper end of eps, mass
a = K0
while a < len(P3):
    b = min(len(P3), max(a + 1, int(a * 1.0015)))
    LO.append(arb(a * STEP)); HI.append(arb((b + 2) * STEP)); W.append(sum(P3[a:b], arb(0))); a = b
QM = arb(E0).sqrt() * arb('1.01'); SG = ((QM / 2).sin() / (QM / 2)) ** 2
assert arb(E0) <= SG * QM * QM                                       # so |q_j| <= QM and eps >= SG |q|^2 in the origin region
N0 = (arb(E0) / SG) ** arb(1.5) / (6 * pi * pi)                      # volume of the origin region
J1 = 3 * N0 / E0; JH = arb(1.5) * N0 / arb(E0).sqrt()                # integrals of 1/eps and eps^(-1/2) over it


def ent(x):                                                          # s(x) = (1+x)log(1+x) - x log x, x > 0
    return (1 + x) * (1 + x).log() - x * x.log()


def pos(x):                                                          # upper bound of max(x, 0)
    return x if x > 0 else arb(max(0.0, float(x.upper()) * (1 + 1e-15)))


def cell_T(rho, U, c):
    """least margin of one temperature cell, or None if something is not proved"""
    s = arb(c['s']); Ta, Tb = (arb(t) for t in c['T']); nu = arb(c['nu'])
    if not (0 <= c['T'][0] < c['T'][1] and s > 0 and s < 1 and nu > 0):
        return None
    r = rho * (1 - s); big = bool(rho >= 1); jens = rho * (rho - 1) if big else arb(0)
    if not Tb * J1 + sum((w / (e / Tb).expm1() for e, w in zip(LO, W)), arb(0)) < r:      # s < f(T)
        return None
    # trial state: b = 1/(exp((eps+nu)/Tm)-1)
    Tm = (Ta + Tb) / 2 if c['T'][0] > 0 else arb(0.7) * Tb
    b0 = 1 / (nu / Tm).expm1(); bl = [1 / ((e + nu) / Tm).expm1() for e in LO]; bh = [1 / ((e + nu) / Tm).expm1() for e in HI]
    rb = N0 * b0 + sum((w * b for w, b in zip(W, bl)), arb(0))
    if not rb < rho:
        return None
    base = sum((w * (-nu * b - Tm * (1 + b).log()) for w, b in zip(W, bh)), arb(0))       # int (eps b - Tm s(b)), origin dropped
    sup = N0 * ent(b0) + sum((w * ent(b) for w, b in zip(W, bl)), arb(0)); slo = sum((w * ent(b) for w, b in zip(W, bh)), arb(0))
    inter = U / 2 * (2 * rho * rho - (rho - rb) ** 2 - jens)
    F = (base + (Tm - Ta) * sup + inter, base - (Tb - Tm) * slo + inter)
    x0 = 2 * U * rho * rho - U * jens; m1 = 2 * U * rho - (U * (rho - 1) if big else 0)
    least = None; last = 0.0; memo = {}
    for gc in c['g_cells']:
        g1, g2 = gc['g']; eta, xi = gc['eta'], gc['xi']
        if g1 != last or not g1 < g2 or eta < 0 or xi < 0:
            return None
        last = g2; elo = 6 * rho * (1 - arb(g2)); ehi = 6 * rho * (1 - arb(g1))
        if xi not in memo:
            memo[xi] = N0 + sum((w * (-xi * e / Tb).exp() for e, w in zip(LO, W)), arb(0))
        top = m1 + ((arb(xi) - 1) * (ehi if xi >= 1 else elo) + arb(eta) * Tb * r + Tb * (-arb(eta)).exp() * memo[xi]) / rho
        if top < 0:
            continue                                                 # M_0 > 0 is violated: no state with such a g
        cells = gc['M_cells']
        if not cells or cells[0]['M'][0] != 0 or not (arb(cells[-1]['M'][1]) > top or arb(cells[-1]['M'][1]) > x0 / (s * rho)):
            return None
        lastM = 0.0
        for mc in cells:
            if mc['M'][0] != lastM or not mc['M'][0] < mc['M'][1] or mc['lam'] not in (0, 1) or not arb(mc['lam']) + arb(mc['omega']) >= 0:
                return None
            lastM = mc['M'][1]
            v = psi(rho, s, r, (Ta, Tb), elo, ehi, g2, mc, x0, F)
            if v is None or not v > 0:
                return None
            v = float((v / rho).lower()); least = v if least is None else min(least, v)
    return least if last == 1.0 else None


def psi(rho, s, r, TT, elo, ehi, g2, mc, x0, F):
    """lower bound of min(Psi(T'), Psi(T'')) for one cell"""
    Tb = TT[1]; lam = mc['lam']; al = arb(mc['alpha']); om = arb(mc['omega']); cg = lam + om
    th = pos(rho * (arb(g2) - s)); x = pos(x0 - s * rho * arb(mc['M'][0])); M = arb(mc['M'][1])
    top = 1 + th / (s * rho)                                         # eps*kappa <= top
    BI = Tb * top * J1 + top.sqrt() * (N0 + M.sqrt() * JH) / 2       # integral of the cap over the origin region
    org = -pos(-al) * BI; e0 = N0 * (1 + (1 + BI / N0).log()) if lam else arb(0)
    V = [org - T * e0 for T in TT]
    for e, w in zip(LO, W):
        ke = 1 + th * x / (s * rho * (e * th + x)) if x > 0 else arb(1)
        root = (ke * (1 + M / e)).sqrt(); cap = ((root - 1) + 2 * root / ((e * (e + M) / ke).sqrt() / Tb).expm1()) / 2
        c = al + cg * e
        if lam == 0:
            v = c * cap
            if not v >= 0:
                V[0] += w * v; V[1] += w * v
            continue
        sc = ent(cap); slope = (1 + 1 / cap).log()                   # s'(cap)
        for j, T in enumerate(TT):
            if j == 0 and not T > 0:                                 # T' = 0: no entropy
                v = c * cap
                if v >= 0:
                    continue
            elif c < T * slope:
                v = c * cap - T * sc                                 # the minimum over [0, cap] is at cap
            elif c > 0:
                v = T * (-((-c / T).expm1())).log()                  # minimum over all occupations
            else:
                return None
            V[j] += w * v
    tail = al * r + om * (ehi if mc['omega'] >= 0 else elo)
    d = [v - tail - lam * f for v, f in zip(V, F)]
    return d[0] if d[0] < d[1] else (d[1] if d[1] < d[0] else arb(min(float(d[0].lower()), float(d[1].lower()))))


def check(row, change=None):
    rho, U, sstar, T0 = row[:4]; cert = json.load(open(os.path.join(HERE, 'certificates', row[6])))
    cells = cert['cells']
    if (cert['rho'], cert['U'], cert['T0']) != (rho, U, T0):
        return None
    if Fraction(cells[0]['T'][1]) < Fraction(T0) or cells[-1]['T'][0] != 0 or any(p['T'][0] != q['T'][1] for p, q in zip(cells, cells[1:])):
        return None
    if min(Fraction(c['s']) for c in cells) < Fraction(sstar):
        return None
    rho, U = arb(rho), arb(U)
    if change == 'U':
        U = U * arb('1.25') + arb('0.02')
    if change:
        cells = [dict(cells[0])]
    if change == 's':
        cells[0]['s'] /= 2
    if change == 'T':
        cells[0]['T'] = [cells[0]['T'][0], 1.3 * cells[0]['T'][1]]
    out = []
    for c in cells:
        v = cell_T(rho, U, c)
        if v is None:
            return None
        out.append(v)
    return min(out), len(cells), sum(len(g['M_cells']) for c in cells for g in c['g_cells'])


if __name__ == '__main__':
    rows = [l.split() for l in open(os.path.join(HERE, 'cases.txt')) if l[0] != '#']
    for x in sys.argv[1:]:
        if '/' in x:
            i, n = map(int, x.split('/')); rows = rows[i - 1::n]
    if 'control' in sys.argv:
        wrong = 0
        for r in rows:
            for ch, txt in (('U', 'U raised by 25% + 0.02'), ('s', 's halved'), ('T', 'T_0 raised by 30%')):
                ok = check(r, ch); wrong += ok is not None
                print('rho=%s U=%s, %s: %s' % (r[0], r[1], txt, 'not proved' if ok is None else 'ACCEPTED'))
        print('REFUSED: none of the changed statements is accepted' if not wrong else 'ACCEPTED %d changed statements' % wrong)
        sys.exit(1 if not wrong else 0)
    print('law of eps: %d cells, integral of 1/eps in [%.4f, %.4f]' % (len(LO), float(sum((w / e for e, w in zip(HI, W)), arb(0))), float(sum((w / e for e, w in zip(LO, W)), J1))))
    bad = 0
    for r in rows:
        v = check(r); bad += v is None
        print('rho=%-5s U=%-6s a condensate fraction above %s for 0 < T <= %-7s' % (r[0], r[1], r[2], r[3]), 'NOT PROVED' if v is None else 'proved; margin/rho >= %.5f, %d temperature cells, %d cells' % v, flush=True)
    print('RESULT %d of %d rows proved' % (len(rows) - bad, len(rows)))
    sys.exit(1 if bad else 0)
