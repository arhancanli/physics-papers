"""Numerical constants of Sections 2, 7 and 9 and the free critical temperatures, in ball arithmetic (Arb).

usage: python3 constants_ball.py [control]
"""
import sys
from flint import arb, ctx
ctx.prec = 80
A = lambda x: arb(str(x)); pi = arb.pi(); z32 = arb(1.5).zeta(); H = arb(1) / 2; out = []


def claim(text, ok):
    out.append(bool(ok)); print('%-86s %s' % (text, 'ok' if ok else 'NOT PROVED'))


def rho_c(T, M=3000):
    """enclosure of rho_c(T) = sum q_n; tail between two explicit bounds (Lemma 2.1 (ii) and the display in Section 13.1, 'Constants')"""
    T = A(T); s = sum((((-2 * n / T).exp() * (2 * n / T).bessel_i(0)) ** 3 for n in range(1, M + 1)), arb(0))
    y = 2 * arb(M + 1) / T; c = (T / (4 * pi)) ** A(1.5)
    low = c * (pi * (arb(M + 1) / T).sqrt()).erf() ** 3 * 2 / arb(M + 1).sqrt()
    up = c * ((1 + A('.2072') / y) + (-y).exp() * (2 * pi * y).sqrt() / 2) ** 3 * 2 / arb(M).sqrt()
    return s + low, s + up


def loss_a(C):
    """Section 7.4, s = f/2, u = f^4/C: the bound of (f - s)/f, which has to be below 1/2"""
    return (A('9.74') + A('1.99')) / arb(C).sqrt() + A('12.6') / C


def loss_b(C):
    """Section 9.5, T >= 2 T_c, T <= 5.6, u = 1/C: the bound 2.5 U beta rho n_0 with n_0 <= 4 * 51.6, which has to be below 1/3"""
    return A('2.5') * 4 * A('51.6') / (2 * A('2.68') * C)


control = 'control' in sys.argv
if control:                                                          # wrong statements with the same formulas
    lo, hi = rho_c('5.58'); claim('rho_c(5.58) > 1', lo > 1)
    claim('Theorem 1.1(a) with u <= f^4/450: s = f/2 excluded', loss_a(450) < H)
    claim('Theorem 1.1(b) with u <= 1/250 for T >= 2 T_c', loss_b(250) < arb(1) / 3)
    bad = sum(out); true = bool(rho_c('5.6')[0] > 1 and loss_a(610) < H and loss_b(300) < arb(1) / 3)
    print('%-86s %s' % ('the same three formulas with the constants of the paper, 5.6, 610 and 300', 'ok' if true else 'NOT PROVED'))
    if not true: print('CONTROL WITHOUT MEANING: the true constants are refused too'); sys.exit(0)
    print('REFUSED: none of the changed statements is proved' if not bad else 'ACCEPTED %d' % bad); sys.exit(0 if bad else 1)
c1 = A('.2274'); c2 = A('.1741'); c3 = A('.0486'); up = A('7.51'); dn = A('2.68')
claim('pi^(3/2) zeta(3/2)/64 <= .2274 and pi^(3/2)/32 <= .1741', pi ** A(1.5) * z32 / 64 <= c1 and pi ** A(1.5) / 32 <= c2)
claim('(4 pi)^(-3/2) zeta(3/2) erf(pi/sqrt(5.6))^3 >= .0486', (4 * pi) ** A(-1.5) * z32 * (pi / A('5.6').sqrt()).erf() ** 3 >= c3)
claim('.2274^(-2/3) >= 2.68 and .0486^(-2/3) <= 7.51', c1 ** (arb(-2) / 3) >= dn and c3 ** (arb(-2) / 3) <= up)
lo, hi = rho_c('5.6'); claim('rho_c(5.6) > 1, so T_c(1) < 5.6;  rho_c(5.6) in [%.5f, %.5f]' % (float(lo), float(hi)), lo > 1)
for rho, a, b in (('0.01', '.3011', '.3012'), ('0.1', '1.2664', '1.2665'), ('1', '5.5909', '5.5911'), ('2', '9.6896', '9.6898')):
    claim('T_c(%s) lies between %s and %s' % (rho, a, b), rho_c(a, 8000)[1] < A(rho) and rho_c(b, 8000)[0] > A(rho))
claim('limit of T_c/rho^(2/3): 4 pi/zeta(3/2)^(2/3) in [6.6250, 6.6251]', A('6.6250') < 4 * pi / z32 ** (arb(2) / 3) and 4 * pi / z32 ** (arb(2) / 3) < A('6.6251'))
claim('(7 pi/48) sqrt(2) 7.51 <= 4.87;  2 (pi/16) 8 <= 3.15', 7 * pi / 48 * arb(2).sqrt() * up <= A('4.87') and pi <= A('3.15'))
k = pi / 3 * up / 8; claim('2 k^(1/2) <= 1.99 for k = 7.51 pi/24;  (610 k)^(-1/2) <= 32', 2 * k.sqrt() <= A('1.99') and (1 / (610 * k)).sqrt() < 32)
claim('s = f/2: (9.74 + 1.99)/sqrt(610) + 12.6/610 <= .4957', loss_a(610) <= A('.4957'))
claim('s > f/2: 9.74 + 1.99 + 12.6/sqrt(610) <= 12.25 < 12.4', A('9.74') + A('1.99') + A('12.6') / arb(610).sqrt() <= A('12.25'))
v = (1 / A('1.72')) ** (arb(2) / 3); claim('1/v + (7 pi/48) 7.51 v^(1/2) <= 4.31 for v = 1.72^(-2/3)', 1 / v + 7 * pi / 48 * up * v.sqrt() <= A('4.31'))
claim('(2 (.1741)/.0486)^2 + 1/4 <= 51.6;  (2 (.1741) 5.6)^2 + 1/22.4 <= 3.85', (2 * c2 / c3) ** 2 + arb(1) / 4 <= A('51.6') and (2 * c2 * A('5.6')) ** 2 + 1 / A('22.4') <= A('3.85'))
claim('T >= 2 T_c: 2.5 * 4 * 51.6/(2 * 2.68 * 300) < 1/3 and 2.5 * 4 * 3.85/300 < 1/3', loss_b(300) < arb(1) / 3 and A('2.5') * 4 * A('3.85') / 300 < arb(1) / 3)
m = A('2.5') * c2 * 2; claim('T <= 2 T_c: both losses <= 25.8 u rho/eta, and 2 * 25.8 < 300', m * (2 * up * A('51.6')).sqrt() <= A('25.8') and m * A('3.85').sqrt() * 2 * up <= A('25.8'))
print('RESULT %d of %d statements proved' % (sum(out), len(out))); sys.exit(0 if all(out) else 1)
