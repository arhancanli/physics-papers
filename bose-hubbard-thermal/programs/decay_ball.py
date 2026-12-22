"""Exponential decay for all T >= T_1 (Theorem 1.3, second half): R(T) > rho in ball arithmetic (Arb).

usage: python3 decay_ball.py [control]
R(T) = sum_{n<=n_max} q_n exp(n*b_m - n*beta*U*rho - U*S_n), beta = 1/T, b_m = -(1/2) log(1-(1-exp(-U beta)) q_1),
q_n = (exp(-y) I_0(y))^3 with y = 2 n beta, S_n = (beta n/2) sum_{k<n} q_k q_{n-k}/q_n.
beta runs through (0, 1/T_1] in intervals; q_n decreases in beta, so each interval needs its two ends only.
"""
import os, sys
from flint import arb, ctx
ctx.prec = 64
HERE = os.path.dirname(os.path.abspath(__file__))


def q(b, n):
    return [None] + [((-2 * k * b).exp() * (2 * k * b).bessel_i(0)) ** 3 for k in range(1, n + 1)]


def check(rho, U, T1, n, ratio=1.002):
    rho, U = arb(rho), arb(U); b2 = arb((1 / arb(T1)).upper()); q2 = q(b2, n); least = 9.; cells = 0
    while True:
        small = bool(b2 * (1 + U * rho) < arb(2e-3))
        b1 = arb(0) if small else arb((b2 / ratio).lower())
        q1 = [None] + [arb(1)] * n if small else q(b1, n)
        bm = -(1 - (1 - (-U * b1).exp()) * q2[1]).log() / 2           # lower bound of beta*m_* on [b1, b2]
        tot = arb(0)
        for k in range(1, n + 1):
            S = b2 * k / 2 * sum((q1[j] * q1[k - j] for j in range(1, k)), arb(0)) / q2[k]
            tot += q2[k] * (k * bm - k * b2 * U * rho - U * S).exp()
            if tot > rho * arb('1.02'):
                break
        cells += 1
        if not tot > rho:
            return None
        least = min(least, float(((tot - rho) / rho).lower()))
        if small:
            return least, cells
        b2, q2 = b1, q1


if __name__ == '__main__':
    rows = [l.split() for l in open(os.path.join(HERE, 'cases.txt')) if l[0] != '#']; bad = 0; control = 'control' in sys.argv
    for r in rows:
        T1 = '%.6g' % (.95 * float(r[4])) if control else r[4]
        v = check(r[0], r[1], T1, int(r[5])); bad += v is None
        print('rho=%-5s U=%-6s exponential decay for T >= %-8s' % (r[0], r[1], T1), 'not proved' if v is None else 'proved; (R-rho)/rho >= %.4f, %d intervals' % v, flush=True)
    if control:
        ok = bad == len(rows); print('REFUSED: no row is proved with T_1 lowered by 5%' if ok else 'ACCEPTED %d rows' % (len(rows) - bad)); sys.exit(1 if ok else 0)
    print('RESULT %d of %d rows proved' % (len(rows) - bad, len(rows))); sys.exit(1 if bad else 0)
