"""Exact arithmetic for the numbers used by hand in the paper (fractions only, no floating point in any decision).
 1. Lemma 5.4: Xi(rho) >= 0.2668 > 17/64 on [0,1/2]  (interval arithmetic with fractions).
 2. Section 6: (18+2U)/2 <= 31 for U <= 43/2;  (U/2)(r-1)-12 = 1 at r = 1+26/U.
 3. Section 11: b is the bound for -mu/6 obtained from Lemma 5.4 (polynomial identity, checked at more points than its degree).
 4. Section 12: 0.0105^2 > 10^-4;  ratio of the two sides of the theorem >= 3.5*10^5;  10^-4/8 = 1.25*10^-5.
Usage: inputs.py [control]"""
import sys
from fractions import Fraction as F
CONTROL = len(sys.argv) > 1 and sys.argv[1] == 'control'
ok = True


def say(name, value):
    global ok
    ok &= bool(value)
    print(('ok   ' if value else 'BAD  ') + name)


def mul(a, b):
    p = [x * y for x in a for y in b]
    return min(p), max(p)


def add(*t):
    return sum(x[0] for x in t), sum(x[1] for x in t)


def scale(c, a):
    return (c * a[0], c * a[1]) if c >= 0 else (c * a[1], c * a[0])


SIG = (F(4472135954, 10**10), F(4472135955, 10**10))      # 1/sqrt(5)
assert 5 * SIG[0]**2 < 1 < 5 * SIG[1]**2


def xi(lo, hi):                                             # interval for Xi on [lo,hi]
    r = (lo, hi)
    m = (1 - hi, 1 - lo)
    inner = add(m, scale(F(3, 10), mul(mul(r, r), m)), scale(2, mul(SIG, mul(r, m))))
    return mul(m, add(scale(2, SIG), scale(F(3, 10), r), scale(F(-1, 5), inner), (F(-43, 120),) * 2))


def smallest(n=4000):
    return min(xi(F(i, 2 * n), F(i + 1, 2 * n))[0] for i in range(n))


low = smallest()
if CONTROL:
    bad = low >= F(267, 1000) or xi(F(1, 2), F(1, 2))[1] >= F(267, 1000)
    print('refuted: Xi >= 0.267 on (0,1/2]; Xi(1/2) <= %.6f' % xi(F(1, 2), F(1, 2))[1] if not bad else 'WRONG: Xi >= 0.267 accepted')
    bad2 = F(100, 10**4)**2 > F(1, 10**4)
    print('refuted: 0.0100 in the place of 0.0105 leaves no margin' if not bad2 else 'WRONG')
    print('RESULT CONTROLS REFUTED' if not (bad or bad2) else 'RESULT FAIL')
    sys.exit(0)
say('Lemma 5.4: Xi >= %.6f on [0,1/2] (needed 0.2668 > 17/64 = %.6f)' % (low, F(17, 64)), low >= F(2668, 10**4) > F(17, 64))
U = F(43, 2)
say('Section 6: (18+2U)/2 <= 31 at U = 43/2', (18 + 2 * U) / 2 <= 31)
say('Section 6: r[(U/2)(r-1)-12] = r at r = 1+26/U', all((u / 2) * (F(26) / u) - 12 == 1 for u in (F(1, 7), F(3), U)))


def bound(rho, y, v):                                       # [G - rho'(1-rho') - (17/64)rho'^2]/(v rho)
    g = rho * (1 - rho) + y * rho**2
    q = (1 - v) * rho
    return (g - q * (1 - q) - F(17, 64) * q**2) / (v * rho)


pts = [F(i, 11) for i in range(1, 6)]
say('Section 11: formula for b', all(bound(r, y, v) == 1 - (2 - v) * r + r / v * (y - F(17, 64) * (1 - v)**2)
                                     for r in pts for y in pts for v in pts + [F(1)]))
say('Section 11: b >= 1-2 rho and 43/6 > 2', all(bound(r, F(17, 64), v) >= 1 - 2 * r for r in pts for v in pts + [F(1)]) and F(43, 6) > 2)
say('Section 12: 0.0105^2 = 1.1025*10^-4', F(105, 10**4)**2 == F(11025, 10**8))
c = F(1, 80000)
say('Theorem 2.1: 10^-4/8 = 1.25*10^-5; upper/lower side >= 3.5*10^5 (value %.0f)' % (1 / (c * U / (U + 26) / 2)),
    c == F(125, 10**7) and 1 / (c * U / (U + 26) / 2) >= 350000)
print('RESULT PASS' if ok else 'RESULT FAIL')
