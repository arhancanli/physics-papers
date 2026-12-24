# Certificate of Lemma 5.2, program 2: exact rational arithmetic, own series with remainders for ln and exp, end points of monotone cells.
# No interval library. usage: certificate_2.py | certificate_2.py A B c
import sys
from fractions import Fraction as F
def ln_low(x, n=24):                                   # ln x = 2 artanh((x-1)/(x+1)): partial sums are lower bounds
    k = 0
    while x > F(3, 2): x = x / F(3, 2); k += 1
    y = (x - 1) / (x + 1); return sum(2 * y**(2*j + 1) / (2*j + 1) for j in range(n)) + k * L_low
def ln_up(x, n=24):
    k = 0
    while x > F(3, 2): x = x / F(3, 2); k += 1
    y = (x - 1) / (x + 1); return sum(2 * y**(2*j + 1) / (2*j + 1) for j in range(n)) + 2 * y**(2*n + 1) / (2*n + 1) / (1 - y*y) + k * L_up
y5 = F(1, 5); L_low = sum(2 * y5**(2*j + 1) / (2*j + 1) for j in range(24)); L_up = L_low + 2 * y5**49 / 49 / (1 - y5*y5)   # ln(3/2)
rnd = lambda x, up: F((x.numerator * 10**15) // x.denominator + (1 if up else 0), 10**15)
def exp_up(x):                                         # 0 <= x < 1
    s = t = F(1)
    for j in range(1, 12): t = t * x / j; s += t
    return s + t * x / 12 / (1 - x)
def G_low(m, h, d):                                    # lower bound of G_d(M) for all M in [m, h]: both terms decrease in M
    first = F(3, 2) * rnd(ln_low(1 + 1 / (h*h + d)), 0)
    r = rnd(m + 1 / (2*m) - 1 / (8*m**3), 0); assert r*r <= m*m + 1
    c = 1 / r; g = (-c + rnd(ln_up(1 / (1 - c)), 1)) / (c*c)
    return first - 3 * g * d / ((m*m + 1) * (m*m + 1 + d))
def b_low(m, h):                                       # b increases with a (y e^{12a} is small), so a lower bound of a may be used
    g = [G_low(m, h, d) for d in range(8)]; a = g[7] / 6; s = sum(g)
    if a <= 0 or s <= 0: return F(-1)
    y = rnd(exp_up(12*a) / (m**3 * (1 + s + s*s/2 + s**3/6)), 1); assert 12 * y / (1 - 7*y)**3 * (1 + 21*y*y) < 1 and 7*y < 1
    return a - y / (1 - 7*y) - 7 * y**3 / (1 - 7*y)**2
def run(A, B, c, n):
    m = A; cells = 0; worst = F(9)
    while m < B:
        h = m * (1 + F(1, n)); h = B if h >= B else F(int(h * 10**6) + 1, 10**6)
        v = b_low(m, h) * m * m
        if v <= c: print('NOT CERTIFIED at M = %.5f: lower bound of M^2 b %.5f' % (float(m), float(v))); return False
        worst = min(worst, v); cells += 1; m = h
    print('M in [%s, %s]: M^2 b >= %s, cells %d, smallest lower bound %.5f' % (A, B, c, cells, float(worst))); return True
if len(sys.argv) == 4: ok = run(*map(F, sys.argv[1:]), 2000)
else: ok = all([run(F(6), F(7), F(1, 50), 2000), run(F(7), F(10), F(1, 25), 600), run(F(10), F(100), F(1, 10), 200)])
print('RESULT certificate 2 ' + ('PASS' if ok else 'FAIL')); sys.exit(not ok)
