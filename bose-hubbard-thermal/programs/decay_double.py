"""Exponential decay for all T >= T_1 (Theorem 1.3, second half): second program, double precision, slack 1e-7.

usage: python3 decay_double.py [control]
The Bessel function is replaced by the trapezoidal sum over 2048 points of exp(-y(1-cos t)); other intervals than decay_ball.py.
"""
import os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); GRID = 1 - np.cos(2 * np.pi * np.arange(2048) / 2048)


def check(rho, U, T1, nmax, ratio=1.0015):
    n = np.arange(1, nmax + 1); b = 1 / T1; assert 2 * nmax * b < 20000
    q = lambda b: np.exp(-np.multiply.outer(2 * n * b, GRID)).mean(-1) ** 3
    q2 = q(b); last = False; least = 9.
    while True:
        b1 = 0. if last else b / ratio; q1 = np.ones(nmax) if last else q(b1)
        conv = np.convolve(q1, q1)[:nmax]; conv = np.concatenate([[0.], conv[:nmax - 1]])        # conv[k-1] = sum_{j<k} q_j q_{k-j}
        bm = -.5 * np.log(1 - (1 - np.exp(-U * b1)) * q2[0])
        least = min(least, (q2 @ np.exp(n * bm - n * b * U * rho - U * b * n / 2 * conv / q2) - rho) / rho)
        if last or least < 1e-7:
            return least
        b, q2 = b1, q1; last = b < 1.5e-3 / (1 + U * rho)


if __name__ == '__main__':
    rows = [l.split() for l in open(os.path.join(HERE, 'cases.txt')) if l[0] != '#']; bad = 0; control = 'control' in sys.argv
    for r in rows:
        T1 = float(r[4]) * (.95 if control else 1.); v = check(float(r[0]), float(r[1]), T1, int(r[5])); ok = v > 1e-7; bad += not ok
        print('rho=%-5s U=%-6s exponential decay for T >= %-8.6g %s' % (r[0], r[1], T1, 'accepted; (R-rho)/rho %.4f' % v if ok else 'not accepted'), flush=True)
    if control:
        ok = bad == len(rows); print('REFUSED: no row is accepted with T_1 lowered by 5%' if ok else 'ACCEPTED %d rows' % (len(rows) - bad)); sys.exit(1 if ok else 0)
    print('RESULT %d of %d rows accepted' % (len(rows) - bad, len(rows))); sys.exit(1 if bad else 0)
