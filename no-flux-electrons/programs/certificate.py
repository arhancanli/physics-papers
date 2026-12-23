# Certificate, exact rational arithmetic: the mean Y(q) of [ (1/l + 1/(12-l))/2 - 2q + 6q^2 ]^{1/2} at q = 0.11 is at most 0.2519932,
# and a_*(alpha) >= 1/2 - 3q - (1+alpha) Y^2/(8q) >= 0.0256 for every 0 <= alpha <= 1.
# u = ((cos p1 + cos p2 + cos p3)/3)^2.  The bracket is g(u)^2 = 1/(6(1-u)) - c, c = 2q - 6q^2.
# Majorant m(u) = A + B/(1-u) + C u + E u^2 + F u^3 with rational coefficients. Checked exactly: (1-u) m(u) >= 0 and (1-u)^2 (m^2 - g^2) >= 0 on [0,1]
# (Bernstein coefficients). Means: of u^k, exact numbers of closed walks on Z^3; of 1/(1-u), 6 beta with beta < 0.2527311 (Watson; enclosed in constants.py).
# usage: certificate.py [control]     The control claims the smaller bound 0.24 and must be refused.
import sys
from fractions import Fraction as Fr
from math import comb, factorial as f
bound = Fr(24, 100) if sys.argv[1:] == ['control'] else Fr(2519932, 10**7)
q = Fr(11, 100); c = 2*q - 6*q**2; beta = Fr(2527311, 10**7)
co = [Fr(842671, 10000000), Fr(68387, 1250000), Fr(2667347, 5000000), Fr(-33466, 78125), Fr(3210877, 5000000)]
def moment(k):
    n = 2*k
    return Fr(sum(f(n)//(f(i)*f(j)*f(k-i-j))**2 for i in range(k+1) for j in range(k+1-i)), 6**n)
def mul(a, b):
    r = [Fr(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] += x*y
    return r
def add(a, b): return [(a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0) for i in range(max(len(a), len(b)))]
def bernstein(p, a, b):
    n = len(p)-1; r = [Fr(0)]*(n+1)
    for i, x in enumerate(p):
        for j in range(i+1): r[j] += x*comb(i, j)*a**(i-j)*(b-a)**j
    return [sum(r[j]*Fr(comb(k, j), comb(n, j)) for j in range(k+1)) for k in range(n+1)]
def positive(p, a=Fr(0), b=Fr(1), depth=0):
    if min(bernstein(p, a, b)) > 0: return True
    m = (a+b)/2
    return depth < 40 and positive(p, a, m, depth+1) and positive(p, m, b, depth+1)
A, B, C, E, F = co; one = [Fr(1), Fr(-1)]
line = add(mul([A, C, E, F], one), [B])
square = add(mul(line, line), [-x for x in mul([Fr(1, 6)-c, c], one)])
mean = A + 6*beta*B + C*moment(1) + E*moment(2) + F*moment(3)
a_star = Fr(1, 2) - 3*q - 2*bound**2/(8*q)
ok = True
for text, value in (('majorant >= 0 on [0,1)', positive(line)), ('majorant^2 >= g^2 on [0,1)', positive(square)), ('B >= 0', B >= 0),
                    ('mean of the majorant = %.9f <= %.7f' % (mean, bound), mean <= bound), ('a_* >= %.6f >= 0.0256 for alpha <= 1' % a_star, a_star >= Fr(256, 10**4))):
    print(('CERTIFIED ' if value else 'REFUSED   ')+text); ok = ok and value
print('RESULT', 'ok' if ok else 'refused'); sys.exit(0 if ok else 1)
