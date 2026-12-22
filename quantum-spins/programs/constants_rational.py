# Program 2 of 2: rational lower and upper bounds, standard library only. Independent of program 1.
# An interval is a pair (lo, hi) of fractions with denominator 2^700; every step rounds outwards.
from fractions import Fraction as Q
from math import isqrt, factorial
G = 2**700
def dn(x): return Q(x.numerator*G//x.denominator, G)
def up(x): return -dn(-x)
def add(*v): return (sum(x[0] for x in v), sum(x[1] for x in v))
def mul(x, y): return (dn(x[0]*y[0]), up(x[1]*y[1]))                 # for nonnegative intervals
def power(x, n):
    y = (Q(1), Q(1))
    for _ in range(n): y = mul(y, x)
    return y
def div(x, y): return (dn(x[0]/y[1]), up(x[1]/y[0]))
def root(x): return (Q(isqrt(int(x[0]*G*G)), G), Q(isqrt(int(x[1]*G*G)) + 2, G))
def exp_one(x, side):                                                # exp(x) for a fraction x >= 0, lower (0) or upper (1) bound
    k = 0
    while x > Q(1, 4): x, k = x/2, k + 1
    x = up(x) if side else dn(x)
    y, term = Q(1), Q(1)
    for j in range(1, 90):
        term = up(term*x/j) if side else dn(term*x/j); y += term
    if side: y += 2*x**90/factorial(90)
    for _ in range(k): y = up(y*y) if side else dn(y*y)
    return y
def exp(x): return (exp_one(x[0], 0), exp_one(x[1], 1))
def exp_minus(x): return (dn(1/exp_one(x[1], 1)), up(1/exp_one(x[0], 0)))
def arctan_inv(n):                                                   # arctan(1/n), alternating series
    s = [Q(0), Q(0)]; y = Q(0)
    for j in range(320):
        y += Q((-1)**j, (2*j + 1)*n**(2*j + 1)); s[j % 2] = y
    return (dn(s[1]), up(s[0]))
A, B = arctan_inv(5), arctan_inv(239)
PI = (16*A[0] - 4*B[1], 16*A[1] - 4*B[0])
def c(x): return (Q(x), Q(x))

def p_at_0(s):                                                       # Fourier form; terms with n > 60 are at most twice the first
    v = [exp_minus(c(s*n*n/2)) for n in range(1, 62)]
    x = add(*v[:60]); return (1 + 2*x[0], 1 + 2*x[1] + 4*v[60][1])
def gauss(s, m): return exp_minus(mul(c((2*m + 1)**2/(2*s)), mul(PI, PI)))
def p_at_pi(s):                                                      # Gaussian form
    x = add(*[gauss(s, m) for m in range(5)])
    return mul(root(mul(c(2/s), PI)), (2*x[0], 2*x[1] + 4*gauss(s, 5)[1]))
def second_estimate(s): return mul(root(mul(c(2/s), PI)), mul(c(2), gauss(s, 0)))
def first_estimate(k0, s1):                                          # needs k0 >= 21 and s1 >= 0.6
    lo = hi = Q(0)
    for n in range(1, 41):
        e = exp(c(Q(n*n + n, k0))); y = mul(exp_minus(c(s1*n*n/2)), (e[0] - 1, e[1] - 1)); lo += 2*y[0]; hi += 2*y[1]
    return (lo, hi + 4*exp_minus(c(Q(41**2, 5)))[1])

def show(x):
    return f"{float((x[0] + x[1])/2):.6g}"
bad = 0
def check(name, value, ok):
    global bad
    bad += not ok
    print(f"{name:34s} {show(value):>13s}  {'CERTIFIED' if ok else 'REFUSED'}")

k0, s1, s2 = 1500, Q(7, 10), Q(13, 10)
t = s2/s1 - 1
a, b, m = first_estimate(k0, s1), second_estimate(s1), p_at_pi(s1)
check("first estimate < 0.0047", a, a[1] < Q(47, 10000))
check("second estimate > 0.0051", b, b[0] > Q(51, 10000))
check("second <= p_{s1}(pi)", m, b[1] < m[0])
r = mul(power(p_at_pi(t*s1/2), 4), power(p_at_pi(t*s1/3), 3))        # r = 1 - q_0
M = power(p_at_0(s1), 7)
u = div(r, add(mul((1 - r[1], 1 - r[0]), M), r))                     # u = 1 - p_*
delta, K0 = (u[0]/2, u[1]/2), div(c(4*k0), u)
def between(x, lo, hi): return Q(lo) < x[0] and x[1] < Q(hi)
check("1 - q_0 = 1.87e-54", r, between(r, "1.865e-54", "1.875e-54"))
check("M = 2.17e3", M, between(M, "2.165e3", "2.175e3"))
check("1 - p_* = 8.64e-58", u, between(u, "8.635e-58", "8.645e-58"))
check("delta = 4.3e-58", delta, between(delta, "4.25e-58", "4.35e-58"))
check("K_0 = 7e60", K0, between(K0, "6.5e60", "7.5e60"))
check("10 K_0 > 6.9e61", (10*K0[0], 10*K0[1]), 10*K0[0] > Q("6.9e61"))
e = exp(c(Q(1, 4))); check("(3/2) exp(1/4) < 2", (e[0]*3/2, e[1]*3/2), e[1]*3/2 < 2)
print("RESULT", "all statements CERTIFIED" if bad == 0 else f"{bad} statements REFUSED")
print("Controls with a wrong input; both must be REFUSED:")
x = first_estimate(1300, s1); check("k_0 = 1300: first < 0.0051", x, x[1] < Q(51, 10000))
x, y = first_estimate(k0, Q(6, 10)), p_at_pi(Q(6, 10)); check("s_1 = 0.6: first < p_{s1}(pi)", y, x[1] < y[0])
