# Program 1: ball arithmetic (python-flint, Arb). Certifies the inequality of Section 6.1 of the paper, (15) and (16):
#   for every u = U/T > 0 there is a choice (Q = Lambda, or g = gamma*U) with  e * q * w < 1,
# at kappa/U = 1/k, Omega/T = th.  Closed form of the one-site integral with the error function.
# Usage: python cert_ball.py            (all rows; about one minute, below 100 MB)
import math, resource, sys
from fractions import Fraction as Fr
from flint import arb, ctx
ctx.prec = 80
def A(x): return arb(x.numerator)/x.denominator if isinstance(x, Fr) else arb(x)
E = arb(1).exp(); S2 = arb(2).sqrt()
def Nb(z): return (z/S2).erfc()/2                       # P(N > z)
def rho(th): h = A(th)/2; return h.sinh()/h
def q0(u, th, ga):                                      # one-site integral (11) in the closed form (13)
    al = 4/(th*th); AA = 1+al; r = u.sqrt(); e2 = (-u/2).exp()
    v = e2*(1-2*Nb(A(ga)*r)) + Nb(A(1-ga)*r) - Nb(A(1+ga)*r)
    t = arb(0)
    for c, w in ((0, 2), (1, 1), (-1, 1)):
        lam = Fr(1, 2)+al*ga*ga/2-(al*ga+c)**2/(2*AA)
        t += w*(-u*A(lam)).exp()*Nb(A(ga-c)*(u/A(AA)).sqrt())
    return (v+t/A(AA).sqrt())/(1+e2)
def Fgood(u, k, th, em, ga):                            # good sites integrated out, g = ga*U
    d0 = 1-1/(k*ga); d1 = 1-em/(k*ga); assert d1 > 0
    return 4*E*rho(th)*u*A(em/(k*d1))*(u*A(2/(k*d0))).exp()*q0(u, th, ga)
def Fall(u, k, th, em): return 4*E*rho(th)*u*A(em/k)*(u*A(2/k)).exp()   # Q = Lambda
def ball(a, b): return A((a+b)/2)+arb(0, 1)*A((b-a)/2)
def up(x): return float((x).upper()) if hasattr(x, 'upper') else float(x)
GAM = [Fr(i, 60) for i in range(2, 21)]
def row(k, th, em):
    k, th, em = Fr(k), Fr(th), Fr(em)
    # small u: Fall is increasing in u, so one evaluation at the right end
    u0 = Fr(0); 
    for i in range(1, 4000):
        if Fall(A(Fr(i, 100)), k, th, em) < 1: u0 = Fr(i, 100)
        else: break
    # large u: q0 <= 2 exp(-u(1-g)^2/2) + 4 A^{-1/2} exp(-u lam), lam = (1-g)^2/(2(1+th^2/4))
    best = None
    for ga in GAM:
        if em/(k*ga) >= 1: continue
        lam = (1-ga)**2/(2*(1+th*th/4)); de = lam-2/(k*(1-1/(k*ga)))
        if de > 0 and (best is None or de > best[0]): best = (de, ga, lam)
    de, gb, lam = best
    c = 4*E*rho(th)*A(em/(k*(1-em/(k*gb))))*(2+4/A(1+4/(th*th)).sqrt())
    u1 = Fr(math.ceil(1/de))
    while not c*A(u1)*(-A(de)*A(u1)).exp() < Fr(1, 2).numerator/arb(2): u1 += 1
    # middle: adaptive bisection
    todo = [(u0, u1)]; n = 0; mx = 0.; arg = 0
    while todo:
        a, b = todo.pop()
        if b-a > Fr(1, 2): m = (a+b)/2; todo += [(m, b), (a, m)]; continue
        mid = float((a+b)/2); bst = (9e9, None)
        for ga in GAM:
            if em/(k*ga) >= Fr(19, 20): continue
            f = float(Fgood(A(Fr(mid)), k, th, em, ga).mid())
            if f < bst[0]: bst = (f, ga)
        x = Fgood(ball(a, b), k, th, em, bst[1]); n += 1
        if x < 1 and (b-a < Fr(1, 60)):
            h = float(x.mid())+float(x.rad())
            if h > mx: mx, arg = h, mid
        elif b-a < Fr(1, 2**16): return None, (float(a), bst[0])
        else: m = (a+b)/2; todo += [(m, b), (a, m)]
    return True, (float(u0), float(u1), n, mx, arg)
ROWS = [(17, '1/4', '1.001'), (20, '1/2', '1.01'), (25, '1', '1.1'), (32, '3/2', '1.01'), (40, '2', '1.01'), (52, '5/2', '1.01'),
        (80, '3', '1.1'), (120, '4', '1.01'), (210, '5', '1.01'), (400, '6', '1.01'), (1000, '15/2', '1.01')]
if __name__ == '__main__':
    ok = True
    for k, th, em in ROWS:
        r, d = row(k, th, em); ok &= bool(r)
        if r: print("PROVED U >= %s kappa, Omega/T <= %s, e^m = %s: small u <= %.2f, balls on [%.2f, %.0f]: %d, largest upper bound %.4f near u = %.2f" % (k, th, em, d[0], d[0], d[1], d[2], d[3], d[4]))
        else: print("NOT PROVED", k, th, em, d)
        sys.stdout.flush()
    print("RESULT cert_ball:", "ALL ROWS PROVED" if ok else "FAILED", "; memory %.0f MB" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
