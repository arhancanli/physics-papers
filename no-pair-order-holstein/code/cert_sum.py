# Program 2, separate method, standard library only: decimal arithmetic with directed rounding, NO error function.
# The integral over y = u*t is bounded by an upper sum over cells in t; every factor is monotone in u, so a cell
# [a,b] of u is bounded by values at its ends.  Usage: python cert_sum.py [k th em]   (default: the main rows)
import sys, resource
from decimal import Decimal as D, getcontext, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as Fr
C = getcontext(); C.prec = 18; C.rounding = ROUND_CEILING      # every + * / of positive numbers rounds up
TINY = D(1)+D(10)**-15
def up(x): return D(x.numerator)/D(x.denominator)              # upper bound of a positive fraction
def dn(x):
    with localcontext() as c: c.rounding = ROUND_FLOOR; return D(x.numerator)/D(x.denominator)
def expm(x):                                                   # upper bound of exp(-x), x >= 0 a fraction
    return (-dn(x)).exp()*TINY
def expp(x): return up(x).exp()*TINY                           # upper bound of exp(x)
EUP = D('2.718281828459045236'); PILO = Fr(314159265358979, 10**14)
def sqrtup(x): return up(x).sqrt()*TINY
def rho_up(th):                                                # sinh(h)/h, h = th/2: series, remainder < last term
    h2 = (th/2)**2; t = Fr(1); s = Fr(1); j = 1
    while t > Fr(1, 10**20): t = t*h2/((2*j)*(2*j+1)); s += t; j += 1
    return up(s+t)
def q0_up(a, b, th, ga, N):
    # integrand: sqrt(u/2pi) exp(-u[(t-1)^2/2 + (2/th^2)(t-ga)_+^2]) (1+e^{-ut})^2 / (1+e^{-u/2}), t in (0,infinity)
    T = Fr(2); h = T/N; s = D(0); be = 2/(th*th); r = expm(a*h); et = D(1)
    for j in range(N):
        l = j*h; m = l+h
        d1 = Fr(0) if l <= 1 <= m else min((l-1)**2, (m-1)**2)
        d2 = max(l-ga, Fr(0))**2
        s += expm(a*(d1/2+be*d2))*(1+et)**2                    # et >= exp(-a*l)
        et = et*r
        if l > 1 and a*(d1/2+be*d2) > 60:                      # beyond t = 1 the exponent grows: the cells left out are at most this
            s += 4*N*expm(a*(d1/2+be*d2)); break
    # tail t > 2: integrand <= 4 exp(-u[(t-1)^2/2 + be (t-ga)^2]), integral <= 4 exp(-a(1/2+be(2-ga)^2))/a (derivative of the bracket >= 1)
    s = s*up(h)+4*expm(a*(Fr(1, 2)+be*(2-ga)**2))/dn(a)
    with localcontext() as c:
        c.rounding = ROUND_FLOOR; den = 1+(-up(b/2)).exp()*(D(1)-D(10)**-15)
    return s*sqrtup(b/(2*PILO))/den
def Fgood(a, b, k, th, em, ga, N):
    d0 = 1-1/(k*ga); d1 = 1-em/(k*ga)
    return 4*EUP*RHO*up(b*em/(k*d1))*expp(2*b/(k*d0))*q0_up(a, b, th, ga, N)
def run(k, th, em):
    global RHO
    k, th, em = Fr(k), Fr(th), Fr(em); RHO = rho_up(th)
    u = Fr(0)
    while 4*EUP*RHO*up((u+Fr(1, 50))*em/k)*expp(2*(u+Fr(1, 50))/k) < 1: u += Fr(1, 50)
    u0 = u; n = 0; mx = D(0); ga = Fr(1, 5) if th <= 1 else Fr(3, 20); w = Fr(1, 25); GA = [Fr(i, 60) for i in range(2, 16)]
    # large u as in the paper (2 + 4 A^{-1/2} <= 6)
    best = max(((1-g)**2/(2*(1+th*th/4))-2/(k*(1-1/(k*g))), g) for g in GA if em/(k*g) < 1); de, gb = best
    c = 4*EUP*RHO*up(em/(k*(1-em/(k*gb))))*6; u1 = Fr(int(1/de)+1)
    while c*up(u1)*expm(de*u1) > D('0.9'): u1 += 1
    while u < u1:
        i = GA.index(ga) if ga in GA else 5
        cand = [g for g in GA[max(0, i-1):i+2] if em/(k*g) < Fr(19, 20)] or [g for g in GA if em/(k*g) < Fr(19, 20)][:1]
        ga = min(cand, key=lambda g: Fgood(u, u+w, k, th, em, g, 60))
        f = Fgood(u, u+w, k, th, em, ga, 400)
        if f < 1: u += w; n += 1; mx = max(mx, f); w = min(w*Fr(5, 4), Fr(1, 2)).limit_denominator(1000)
        else:
            w = (w/2).limit_denominator(100000)
            if w < Fr(1, 2000): print("NOT PROVED at u = %.3f, bound %s" % (u, f)); return False
    print("PROVED U >= %s kappa, Omega/T <= %s, e^m = %s: small u <= %.2f, cells up to u = %.0f: %d, largest upper bound %.4f" % (k, th, em, u0, u1, n, mx)); sys.stdout.flush()
    return True
if __name__ == '__main__':
    rows = [tuple(sys.argv[1:4])] if len(sys.argv) > 3 else [(17, '1/4', '1.001'), (20, '1/2', '1.01'), (25, '1', '1.1'), (32, '3/2', '1.01'), (40, '2', '1.01'), (52, '5/2', '1.01'),
        (80, '3', '1.1'), (120, '4', '1.01'), (210, '5', '1.01'), (400, '6', '1.01'), (1000, '15/2', '1.01')]
    ok = all([run(*r) for r in rows])
    print("RESULT cert_sum:", "ALL ROWS PROVED" if ok else "FAILED", "; memory %.0f MB" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
