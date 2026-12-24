# Certificate of the numerical inequality (Lemma 5.2), program 1: ball arithmetic (python-flint), adaptive bisection.
#   b(M) = a - kappa(z e^{12a}),  a = G_7/6,  z = M^-3 exp(-G_0-...-G_7);   claim: M^2 b >= c on [A,B].
# usage: certificate_1.py            the three ranges of the paper
#        certificate_1.py A B c      one range, for example 5 7 1/50 (this one must fail)
import sys
from fractions import Fraction as F
from flint import arb, ctx
ctx.prec = 80
q = lambda x: arb(x.numerator) / x.denominator
ball = lambda lo, hi: (q(lo) + q(hi)) / 2 + arb(0, q(hi - lo) / 2 * arb('1.0000001'))
def G(m2, d):
    c = 1 / (m2 + 1).sqrt(); g = (-c - (1 - c).log()) / (c * c)
    return arb(3) / 2 * (1 + 1 / (m2 + d)).log() - 3 * g * d / ((m2 + 1) * (m2 + 1 + d))
def kappa(z): return z / (1 - 7 * z) + 7 * z**3 / (1 - 7 * z)**2
def value(M):                                          # enclosures of M^2 b, of 1 - 7 z e^{12a}, and of M^2 a
    m2 = M * M; a = G(m2, 7) / 6; P = 3 * M.log()
    for d in range(8): P = P + G(m2, d)
    y = (12 * a - P).exp(); return (a - kappa(y)) * m2, 1 - 7 * y, a * m2
low = lambda x: float(x.lower())
def run(A, B, c):
    todo = [(A, B)]; n = 0; least = 9.
    while todo:
        l, h = todo.pop(); v, r, _ = value(ball(l, h)); n += 1
        if low(v) > c and low(r) > 0: least = min(least, low(v)); continue
        if h - l < F(1, 10**5): print('NOT CERTIFIED near M = %.5f: M^2 b in %s' % (float(l), v)); return False
        m = (l + h) / 2; todo += [(l, m), (m, h)]
    print('M in [%s, %s]: M^2 b >= %s, boxes %d, smallest lower end %.5f' % (A, B, c, n, least)); return True
if len(sys.argv) == 4: ok = run(*map(F, sys.argv[1:]))
else:
    for m in ('5', '5.4', '5.5', '6', '7', '8', '10', '20', '50', '100'):
        v = value(q(F(m))); print('M = %-4s M^2 b = %.5f   M^2 a = %.5f' % (m, float(v[0]), float(v[2])))
    ok = all([run(F(6), F(7), F(1, 50)), run(F(7), F(10), F(1, 25)), run(F(10), F(100), F(1, 10))])
print('RESULT certificate 1 ' + ('PASS' if ok else 'FAIL')); sys.exit(not ok)
