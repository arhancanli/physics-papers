# Program A for version 2 (ball arithmetic, Arb): lower constants c_* (Theorem 2.1) and c_J (Theorem 2.2), upper constants C (Theorem 2.3), values in tesla.
# Every number printed is a proved bound: lower ones are cut, upper ones are rounded up.  The point s of the supremum is found in floating point, the bound at s is evaluated with balls.
# usage: python3 bounds_ball.py [control]      about 10 seconds
import sys, math
from fractions import Fraction as Q
import numpy as np
from flint import arb, acb, fmpq, ctx
ctx.prec = 160; pi = arb.pi()
def b(x): x = Q(x); return arb(fmpq(x.numerator, x.denominator))
I_UP = {2: b('0.64289'), 3: b('0.45535')}; W3_UP = b('0.252732')              # constants_ball.py and constants_walk.py
def cut(x, k): return math.floor(float((x*10**k).lower()) - 1e-9)/10**k        # float(lower()) is within 1e-12 of the ball
def up(x, k): return math.ceil(float((x*10**k).upper()) + 1e-9)/10**k
GRID = np.concatenate([np.geomspace(1e-3, .5, 200), 1 - np.geomspace(.5, 1e-7, 1500)])
def best(f):
    v = [(f(s, math), s) for s in GRID]; s = max(v)[1]; w = [(f(t, math), t) for t in np.linspace(max(s/2, s - (1-s)*.02), s + (1-s)*.02, 201)]
    s = Q(str(round(float(max(w)[1]), 10))); assert 0 < s < 1; return s
class ball: exp = staticmethod(lambda x: arb(x).exp()); sqrt = staticmethod(lambda x: arb(x).sqrt()); pi = pi
def lower(kind, u, l2):                                                        # u = U/J or U_J/J, l2 = lambda^2 as a ball
    def f(s, m, u=float(u), l2=float(l2.mid()), i2=.64289, i3=.45535, w=.252732, c=float):
        th = 1 - 1/(2*l2); r = u/2; sr = m.sqrt(r)
        if kind == 'junction': return s*th*(1 - w*sr) - m.pi**4*th**2*s**4*u/(8192*l2*(1-s)**2)
        if kind == 2: return s*th*(1 - i2*sr) - m.pi**4*th**2*s**4*r/(1024*l2*(1-s)**2)
        al = m.pi*th*s**2*sr/(32*(1-s)*l2); return s*th*(1 - i3*sr) - 12*l2*al*m.exp(-1 - 1/al + c(1)/108)
    s = best(f); return f(b(s), ball, b(u), l2, I_UP[2], I_UP[3], W3_UP, b)
def mean_root(d):                                                              # lower bound for M_d = mean of eps^(1/2) = (4 pi)^(-1/2) INT (1 - p(t)^d) t^(-3/2) dt, t = s^2
    ctx.prec = 80; p = lambda t: (-2*t).exp()*(2*t).bessel_i(acb(0)); f = lambda s, _: 2*(1 - p(s*s)**d)/(s*s); pts = ['1/5000', '1/4', 1, 2, 4, 8, 16]
    m = sum((acb.integral(f, acb(b(x)), acb(b(y))).real for x, y in zip(pts, pts[1:])), arb(0)) + 2*(1 - p(acb(256)).real**d)/16
    ctx.prec = 160; return (m/(4*pi).sqrt()).lower()                            # the part s < 1/5000 is dropped, for s > 16 p is decreasing
M = {2: mean_root(2), 3: mean_root(3)}
def product_energy(d, u):                                                      # upper bound for E(0)/(JV): product state with integer weights
    n = np.arange(-25, 26); m = .9
    for _ in range(300):
        w, v = np.linalg.eigh(np.diag(float(u)/2*n**2.) - d*m*(np.eye(51, k=1) + np.eye(51, k=-1))); f = abs(v[:, 0]); m = f[1:]@f[:-1]
    f = [int(round(x*10**8)) for x in f]; N = sum(x*x for x in f)
    return b(u)/2*b(Q(sum(int(a)**2*x*x for a, x in zip(n, f)), N)) - d*b(Q(sum(x*y for x, y in zip(f, f[1:])), N))**2
def admissible(k, d, u, e):                                                    # is c_1 <= k/10^4 proved?  F(x) = v x^2/(1-x^2) - d x - e is convex: F > 0 and F' > 0 at x
    x = b(Q(k, 10**4)); v = b(u)*M[d]**2/(8*d); return bool(v*x*x/(1-x*x) - d*x - e > 0) and bool(2*v*x/(1-x*x)**2 - d > 0)
def cosine(d, u):
    e = product_energy(d, u); lo, hi = 5000, 10000
    while hi - lo > 1: k = (lo+hi)//2; lo, hi = (lo, k) if admissible(k, d, u, e) else (k, hi)
    return hi
def upper(c, l2):
    m2 = c/l2; g = 1/arb.agm(4 + m2, (m2*(8 + m2)).sqrt()); a = pi/2*(1 - m2*g); return c*(2*pi*g - 4/pi*(a*a/2 - 1 + a.cos()))
if len(sys.argv) > 1:
    acc = [bool(lower(3, '1', b(6400)) > b('0.679')), bool(lower('junction', '31.4', b(6400)) > 0), admissible(8600, 3, '1', product_energy(3, '1')), bool(upper(b(1), b(6400)) < b('5.80'))]
    print('RESULT control accepted, this must not happen' if any(acc) else 'REFUSED c_* > 0.679 and c_1 <= 0.86 at U/J = 1, c_J > 0 at U_J/J = 31.4, C < 5.80 at lambda = 80'); sys.exit(0 if any(acc) else 1)
print('MEANS M_2 >= %.5f M_3 >= %.5f' % (cut(M[2], 5), cut(M[3], 5)))
for d, us in ((3, ('0.01', '0.1', '1', '4')), (2, ('0.1', '1', '4'))):
    for u in us:
        c = cosine(d, u)
        for l in (3, 5, 10, 20, 80, 300): print('GROUND d %d U/J %s lambda %d lower %.5f upper %.5f c_u %.4f' % (d, u, l, cut(lower(d, u, b(l*l)), 5), up(upper(b(Q(c, 10**4)), b(l*l)), 5), c/1e4))
for u in ('0.3', '1', '4', '8', '16', '30'):
    for l in (3, 5, 10, 20, 80, 300): print('JUNCTION U_J/J %s lambda %d lower %.5f upper %.5f' % (u, l, cut(lower('junction', u, b(l*l)), 5), up(upper(b(1), b(l*l)), 5)))
h, e, kB, mu0 = b('6.62607015e-34'), b('1.602176634e-19'), b('1.380649e-23'), arb('1.25663706127e-6', 2e-16); phi = h/(2*e)/(2*pi)
def unit(a, J): return mu0*J/(2*a*phi)*10**9, phi**2/(mu0*a*J)                 # g^2 J/2 in nanotesla, lambda^2
for a, J, u in (('1e-6', '1', '1'), ('1e-5', '24', '0.01')):
    f, l2 = unit(b(a), b(J)*kB); nb = 1 - I_UP[3]*(b(u)/2).sqrt(); one = 1/(1/pi + 2*pi*l2/nb**2)*2*l2; c = cosine(3, u)
    print('SI_GROUND a %s J %s U/J %s lambda %.1f lower %.2f upper %.2f version1 %.2f' % (a, J, u, float(l2.sqrt().mid()), cut(lower(3, u, l2)*f, 2), up(upper(b(Q(c, 10**4)), l2)*f, 2), cut(one*f, 2)))
for a, J, C in (('1e-6', '1', '1e-15'), ('1e-6', '5', '1e-15'), ('1e-5', '24', '1e-15')):
    f, l2 = unit(b(a), b(J)*kB); u = Q('1.602176634e-19')**2*4/Q(C)/(Q(J)*Q('1.380649e-23'))
    print('SI_JUNCTION a %s J %s C_J %s U_J/J %.3f lambda %.1f lower %.2f upper %.2f' % (a, J, C, float(u), float(l2.sqrt().mid()), cut(lower('junction', u, l2)*f, 2), up(upper(b(1), l2)*f, 2)))
print('RESULT all bounds certified in ball arithmetic')
