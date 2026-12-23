# Program B for version 2 (integers and fractions only; no code in common with bounds_ball.py): the same bounds with rational intervals, own exp, log, cos, pi, own mean of eps^(1/2)
# from random walk numbers, own trial states, own choice of s.  usage: python3 bounds_int.py [control]      about 40 seconds
import sys, math
from fractions import Fraction as F
from math import isqrt
S = 10**36
class R:                                                                      # interval [a/S, b/S] with integers a <= b
    __slots__ = ('a', 'b')
    def __init__(s, a, b): s.a, s.b = a, b
    def __add__(s, o): o = R_(o); return R(s.a+o.a, s.b+o.b)
    def __neg__(s): return R(-s.b, -s.a)
    def __sub__(s, o): return s + (-R_(o))
    def __rsub__(s, o): return R_(o) + (-s)
    def __mul__(s, o): o = R_(o); p = (s.a*o.a, s.a*o.b, s.b*o.a, s.b*o.b); return R(min(p)//S, -(-max(p)//S))
    def inv(s):
        if s.a <= 0: raise ZeroDivisionError
        return R(S*S//s.b, -(-S*S//s.a))
    def __truediv__(s, o): return s*R_(o).inv()
    def __rtruediv__(s, o): return R_(o)*s.inv()
    __radd__ = __add__; __rmul__ = __mul__
def R_(x):
    if isinstance(x, R): return x
    x = F(x); return R(x.numerator*S//x.denominator, -(-x.numerator*S//x.denominator))
def root(x): return R(isqrt(x.a*S), isqrt(x.b*S)+1)
def expo(x):                                                                  # exp(x) = exp(x/2^k)^(2^k)
    k = max(0, max(abs(x.a), abs(x.b))*8//S).bit_length(); y = x*F(1, 2**k); t = R_(1); r = R_(1)
    for n in range(1, 25): t = t*y*F(1, n); r = r+t
    r = R(r.a - S//10**24, r.b + S//10**24)                                    # remainder < (1/8)^25/25! * 2, very generous
    for _ in range(k): r = r*r
    return r
def machin():
    def at(n): v = sum(F((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(40)); return R_(v) + R(-S//10**30, S//10**30)
    return 16*at(5) - 4*at(239)
PI = machin(); P4 = PI*PI*PI*PI
def cosi(x):                                                                  # cos on [0,2], decreasing
    def c(y): t = r = F(1); return r + sum((t := -t*y*y/((2*n-1)*(2*n))) for n in range(1, 16))
    return R(R_(c(F(x.b, S))).a - S//10**15, R_(c(F(x.a, S))).b + S//10**15)
I_UP = {2: F('0.64289'), 3: F('0.45535')}; W_UP = F('0.252732')
def search(f):                                                                # golden search for the best s in t = -log(1-s)
    a, b = 1e-3, 16.; g = (5**.5-1)/2
    for _ in range(80):
        x, y = b-g*(b-a), a+g*(b-a); a, b = (a, y) if f(-math.expm1(-x)) > f(-math.expm1(-y)) else (x, b)
    s = F(round(-math.expm1(-a)*10**9), 10**9); assert 0 < s < 1; return s
def low_junction(u, l2):
    uf, lf = float(u), l2.a/S; th = 1-1/(2*lf); n = 1-float(W_UP)*(uf/2)**.5; s = search(lambda s: s*th*n - math.pi**4*th**2*s**4*uf/(8192*lf*(1-s)**2))
    t = 1 - 1/(2*l2); return s*t*(1 - W_UP*root(R_(u/2))) - P4*t*t*(s**4*u/(8192*(1-s)**2))/l2
def low_ground(d, u, l2):
    uf, lf = float(u), l2.a/S; th = 1-1/(2*lf); q = (uf/2)**.5; n = 1-float(I_UP[d])*q; t = 1 - 1/(2*l2); sr = root(R_(u/2)); nb = 1 - I_UP[d]*sr
    if d == 2:
        s = search(lambda s: s*th*n - math.pi**4*th**2*s**4*uf/(2048*lf*(1-s)**2)); return s*t*nb - P4*t*t*(s**4*u/(2048*(1-s)**2))/l2
    A = lambda s: math.pi*th*s*s*q/(32*(1-s)*lf); s = search(lambda s: s*th*n - 12*lf*A(s)*math.exp(-1-1/A(s)+1/108))
    al = PI*t*sr*(s*s/(32*(1-s)))/l2; return s*t*nb - 12*l2*al*expo(F(1, 108) - 1 - 1/al)
def up_const(c, l2):
    m = R_(c)/l2; a, b = 4+m, root(m*(8+m))
    for _ in range(8): a, b = (a+b)*F(1, 2), root(a*b)
    g = 1/R(min(a.a, b.a), max(a.b, b.b)); z = PI*F(1, 2)*(1 - m*g); return c*(2*PI*g - 4/PI*(z*z*F(1, 2) - 1 + cosi(z)))
def mean_root(d, N=1500):                                                     # mean of (2d)^(1/2) (1-x)^(1/2), x = mean of cos; 1-(1-x)^(1/2) = sum a_m x^m, a_m = binom(2m,m)/(4^m (2m-1)) > 0; the odd means vanish
    T = 10**45; c = z = T; t0, t1 = 0, 1; r = 0                                # c = binom(2n,n)/4^n, z = binom(4n,2n)/16^n; rounding up below
    for n in range(N):
        p = c*c//T if d == 2 else c*t1//9**n                                   # return probability after 2n steps
        if n: r += z*p//(T*(4*n-1)) + 2
        t0, t1 = t1, ((10*n*n+10*n+3)*t1 - 9*n*n*t0)//(n+1)**2; c = c*(2*n+1)//(2*n+2) + 1
        for k in (2*n, 2*n+1): z = z*(2*k+1)//(2*k+2) + 1
    r += 2*z*p//T + 2                                                          # sum of a_m over m >= 2N is at most 2 binom(4N,2N)/16^N, the probabilities decrease
    return root(R_(2*d))*(1 - R_(F(r, T)))
M = {d: F(mean_root(d).a, S) for d in (2, 3)}
def trial(d, u):                                                              # integer vector, power iteration
    N = 9 if u >= 1 else 22; f = [10**6//(1+i*i) for i in range(-N, N+1)]; m = F(9, 10); sh = F(int(u*N*N/2) + 2*d)
    for it in range(400 if u >= 1 else 1500):
        g = [(sh - u*(i-N)**2/2)*f[i] + d*m*((f[i-1] if i else 0) + (f[i+1] if i < 2*N else 0)) for i in range(2*N+1)]; top = max(g); f = [int(x/top*10**9) for x in g]
        if it % 20 == 19: m = F(round(F(sum(x*y for x, y in zip(f, f[1:])), sum(x*x for x in f))*10**9), 10**9)
    n2 = sum(x*x for x in f); m = F(sum(x*y for x, y in zip(f, f[1:])), n2); return u/2*F(sum((i-N)**2*x*x for i, x in enumerate(f)), n2) - d*m*m
def admissible(x, d, u, e): v = u*M[d]**2/(8*d); return v*x*x/(1-x*x) - d*x - e > 0 and 2*v*x/(1-x*x)**2 > d
def cosine(d, u): e = trial(d, u); return next(F(k, 10**4) for k in range(5000, 10**4) if admissible(F(k, 10**4), d, u, e))
lo = lambda x, k: (x.a*10**k//S)/10**k
hi = lambda x, k: -(-x.b*10**k//S)/10**k
if len(sys.argv) > 1:
    acc = [low_ground(3, F(1), R_(6400)).a > R_(F('0.679')).b, low_junction(F('31.4'), R_(6400)).a > 0, admissible(F('0.86'), 3, F(1), trial(3, F(1))), up_const(F(1), R_(6400)).b < R_(F('5.80')).a]
    print('RESULT control accepted, this must not happen' if any(acc) else 'REFUSED c_* > 0.679 and c_1 <= 0.86 at U/J = 1, c_J > 0 at U_J/J = 31.4, C < 5.80 at lambda = 80'); sys.exit(0 if any(acc) else 1)
print('MEANS M_2 >= %.5f M_3 >= %.5f' % tuple(math.floor(M[d]*10**5)/1e5 for d in (2, 3)))
for d, us in ((3, ('0.01', '0.1', '1', '4')), (2, ('0.1', '1', '4'))):
    for u in us:
        c = cosine(d, F(u))
        for l in (3, 5, 10, 20, 80, 300): print('GROUND d %d U/J %s lambda %d lower %.5f upper %.5f c_u %.4f' % (d, u, l, lo(low_ground(d, F(u), R_(l*l)), 5), hi(up_const(c, R_(l*l)), 5), c))
for u in ('0.3', '1', '4', '8', '16', '30'):
    for l in (3, 5, 10, 20, 80, 300): print('JUNCTION U_J/J %s lambda %d lower %.5f upper %.5f' % (u, l, lo(low_junction(F(u), R_(l*l)), 5), hi(up_const(F(1), R_(l*l)), 5)))
q2 = 2*F('1.602176634e-19'); kB = F('1.380649e-23'); mu = R(R_(F('1.25663706107')).a, R_(F('1.25663706147')).b)   # mu_0 in units of 1e-6 (CODATA 2022, two standard deviations)
phi = F('6.62607015e-34')/q2*10**15/(2*PI)                                     # Phi_0/2 pi in units of 1e-15 Wb
# units: g^2 J/2 = mu_0 J/(2 a phi) = (mu 1e-6)(x 1e-23)/(2 (a 1e-6)(phi 1e-15)) T = 10 (mu x/2 a phi) nT;  lambda^2 = phi^2/(mu_0 a J) = 1e5 phi^2/(mu a x)
def nT(a, J): x = F(J)*kB*10**23; a = F(a)*10**6; return mu*x*F(1, 2)/(a*phi)*10, phi*phi*10**5/(mu*a*x)
for a, J, u in (('1e-6', '1', '1'), ('1e-5', '24', '0.01')):
    f, l2 = nT(a, J); nb = 1 - I_UP[3]*root(R_(F(u)/2)); one = 2*l2/(1/PI + 2*PI*l2/(nb*nb)); c = cosine(3, F(u))
    print('SI_GROUND a %s J %s U/J %s lambda %.1f lower %.2f upper %.2f version1 %.2f' % (a, J, u, (l2.a/S)**.5, lo(low_ground(3, F(u), l2)*f, 2), hi(up_const(c, l2)*f, 2), lo(one*f, 2)))
for a, J, C in (('1e-6', '1', '1e-15'), ('1e-6', '5', '1e-15'), ('1e-5', '24', '1e-15')):
    f, l2 = nT(a, J); u = q2**2/F(C)/(F(J)*kB)
    print('SI_JUNCTION a %s J %s C_J %s U_J/J %.3f lambda %.1f lower %.2f upper %.2f' % (a, J, C, u, (l2.a/S)**.5, lo(low_junction(u, l2)*f, 2), hi(up_const(F(1), l2)*f, 2)))
print('RESULT all bounds certified with rational intervals')
