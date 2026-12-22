# Program 1 of 2: ball arithmetic (python-flint, 200 bits). A comparison is true only if it holds for the whole balls.
# p_s(x) = sum_n exp(-s n^2/2 + i n x) = sqrt(2 pi/s) sum_m exp(-(x+2 pi m)^2/(2s)) is the Villain weight of the paper.
from flint import arb, ctx
ctx.prec = 200
pi = arb.pi()

def q(a, b): return arb(a)/arb(b)

def p_at_0(s):                                   # Gaussian form; the terms |m| > 6 are at most twice the first of them
    f = lambda m: (-(2*pi*m)**2/(2*s)).exp()
    x = 1 + 2*sum((f(m) for m in range(1, 7)), arb(0))
    return (2*pi/s).sqrt()*(x + 4*f(7)*arb(0.5, 0.5))

def p_at_pi(s):                                  # the same with x = pi
    f = lambda m: (-((2*m + 1)*pi)**2/(2*s)).exp()
    x = 2*sum((f(m) for m in range(7)), arb(0))
    return (2*pi/s).sqrt()*(x + 4*f(7)*arb(0.5, 0.5))

def first_estimate(k0, s1):                      # 2 sum_{n>=1} exp(-s1 n^2/2) (exp((n^2+n)/k0) - 1); needs k0 >= 21 and s1 >= 0.6
    x = 2*sum(((-s1*n*n/2).exp()*((arb(n*n + n)/k0).exp() - 1) for n in range(1, 41)), arb(0))
    return x + 4*(-q(1, 5)*41**2).exp()*arb(0.5, 0.5)

def second_estimate(s1): return 2*(2*pi/s1).sqrt()*(-pi**2/(2*s1)).exp()

def show(x): return x.str(6, radius=False)
bad = 0
def check(name, value, ok):
    global bad
    bad += not ok
    print(f"{name:34s} {value:>13s}  {'CERTIFIED' if ok else 'REFUSED'}")

k0, s1, s2 = 1500, q(7, 10), q(13, 10)
t = s2/s1 - 1
a, b = first_estimate(k0, s1), second_estimate(s1)
check("first estimate < 0.0047", show(a), bool(a < q(47, 10000)))
check("second estimate > 0.0051", show(b), bool(b > q(51, 10000)))
check("second <= p_{s1}(pi)", show(p_at_pi(s1)), bool(b < p_at_pi(s1)))
r = p_at_pi(t*s1/2)**4*p_at_pi(t*s1/3)**3        # r = 1 - q_0
M = p_at_0(s1)**7
u = r/((1 - r)*M + r)                            # u = 1 - p_*
delta, K0 = u/2, 4*k0/u
def between(x, lo, hi): return bool(x > arb(lo)) and bool(x < arb(hi))
check("1 - q_0 = 1.87e-54", show(r), between(r, "1.865e-54", "1.875e-54"))
check("M = 2.17e3", show(M), between(M, "2.165e3", "2.175e3"))
check("1 - p_* = 8.64e-58", show(u), between(u, "8.635e-58", "8.645e-58"))
check("delta = 4.3e-58", show(delta), between(delta, "4.25e-58", "4.35e-58"))
check("K_0 = 7e60", show(K0), between(K0, "6.5e60", "7.5e60"))
check("10 K_0 > 6.9e61", show(10*K0), bool(10*K0 > arb("6.9e61")))
check("(3/2) exp(1/4) < 2", show(q(3, 2)*q(1, 4).exp()), bool(q(3, 2)*q(1, 4).exp() < 2))
print("RESULT", "all statements CERTIFIED" if bad == 0 else f"{bad} statements REFUSED")
print("Controls with a wrong input; both must be REFUSED:")
x = first_estimate(1300, s1); check("k_0 = 1300: first < 0.0051", show(x), bool(x < q(51, 10000)))
x = first_estimate(k0, q(6, 10)); y = p_at_pi(q(6, 10)); check("s_1 = 0.6: first < p_{s1}(pi)", show(y), bool(x < y))
