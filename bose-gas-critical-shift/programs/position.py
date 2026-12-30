# Second certification of the constants: ball arithmetic (python-flint, 160 bit), everything in position space.
# No integral over momenta is used. A function e^{-al y}/y^2 is written as a superposition of Yukawa functions,
#   e^{-al y}/y^2 = int_al^inf e^{-s y}/y ds,
# and two Yukawa functions convolve to 4 pi (e^{-s v}-e^{-t v})/(v (t^2-s^2)).  This gives
#   (e^{-al.}/.^2 * e^{-be.}/.^2)(v) = (4 pi/v) [ int_al^inf e^{-s v} l_be(s) ds + int_be^inf e^{-s v} l_al(s) ds ],   l_be(s) = log|(s+be)/(s-be)| / (2 s),
# and the third-order terms T*, T' become one-dimensional integrals of products of logarithms (integral over v by Frullani).
from flint import arb, acb, ctx
import resource, sys
ctx.prec = 160
A = lambda s: arb(s)
pi = arb.pi(); q = 16*pi**2; nan = acb('nan')
def Lg(z):                                    # logarithm, only where the real part is positive (elsewhere: not a number, forces a subdivision)
    return z.log() if bool(z.real > 0) else nan
def quad(f, lo, hi):                          # rigorous integral of an analytic function over [lo, hi]
    v = acb.integral(lambda z, an: f(z), acb(lo), acb(hi), rel_tol=arb(2)**-70, abs_tol=arb(2)**-100, eval_limit=4000000).real
    if not v.is_finite(): raise SystemExit('RESULT integral failed')
    return v
def quadlog(f, lo, hi):                       # the same with y = e^t
    return quad(lambda t: f(t.exp())*t.exp() if bool(abs(t.imag) < A('1.5')) else nan, A(lo).log(), A(hi).log())
plus = lambda x: x*arb(0.5, 0.5)              # a number in [0, x]
EPS, INF = A('1e-14'), A('1e9')

def spec(be, lo, La, Labs, La1):
    """int_lo^inf l_be(s) La(s) ds, La >= 0 decreasing; Labs = bound near s = 0 (only for lo = 0), La1/s = bound of La for large s"""
    f = lambda s: (Lg(s+be)-Lg(s-be))/(2*s)*La(s)           # s > be
    g = lambda s: (Lg(s+be)-Lg(be-s))/(2*s)*La(s)           # s < be
    tail = plus(A(4)/3*be*La1/(2*INF**2))                   # log((1+x)/(1-x)) <= (8/3) x for x <= 1/2
    d = be-lo
    if bool(d < 0):                                         # no singular point
        return quadlog(lambda t: f(lo+t), EPS, INF-lo) + plus(EPS*f(acb(lo)).real) + tail
    pole = lambda width: plus(width*(1+((2*be+EPS)/EPS).log())/(2*(be-EPS))*La(acb(be-EPS)).real)
    r = quadlog(lambda t: f(be+t), EPS, INF-be) + tail
    if bool(d > EPS):                                       # singular point inside
        r += pole(2*EPS); m = (lo+be)/2
        r += quadlog(lambda t: g(be-t), EPS, (be-lo)/2)
        if bool(lo == 0): r += quadlog(g, EPS, m) + plus(A('1.01')/be*Labs)
        else: r += quad(g, lo, m)
        return r
    return r + pole(EPS)                                    # singular point at the lower end

def third_upper(N, mu, a, M):                 # T*: propagator C_mu, outer line C_M, cut-off e^{-a y}
    La = lambda ka: (lambda s: Lg((mu+M+ka+s)/(2*mu+ka+s)))
    J = lambda al, be, ka: spec(be, al, La(ka), None, M-mu) + (spec(al, be, La(ka), None, M-mu))
    m2 = 2*mu
    return A(N+2)/54*(J(m2, m2, a) + 2*J(m2+a, m2, a) + (1+A(N)/2)*J(m2+a, m2, A(0)))/(q**2*(M*M-mu*mu))

def third_lower(N, a1, lam):                  # T': propagator 1/(4 pi y), outer line g_1, cut-off sum v e^{-r y}
    def K(be, ka):
        La = lambda s: Lg((ka+s+a1)/(ka+s))
        return spec(be, A(0), La, EPS*(1+((a1+ka+EPS)/EPS).log()), a1)
    s = pi**2/4*sum(v*((r+a1)/r).log() for v, r in lam)
    s += 2*sum(v*w*K(r2, r1) for v, r1 in lam for w, r2 in lam)
    s += (1+A(N)/2)*sum(w*K(r2, A(0)) for w, r2 in lam)
    return A(N+2)/54*s/(q**2*a1**2)

def jconst():                                 # j with a = 1/sinh t, inner integral done numerically
    def f(t):
        if not bool(abs(t.imag) < A('0.7')): return nan
        sh = (t.exp()-(-t).exp())/2; ch = (t.exp()+(-t).exp())/2; x = 1/sh
        def g(c, an=None):
            w = 1+x*x*(1+c*c); return w.sqrt() if bool(w.real > 0) else nan
        inner = x*acb.integral(lambda c, an: g(c), acb(0), acb(1), rel_tol=arb(2)**-50, abs_tol=arb(2)**-60)
        return (1+t)**4*inner*ch/(sh*sh)
    ctx.prec = 90
    v = acb.integral(lambda z, an: f(z), acb((1+A(2).sqrt()).log()), acb(60), rel_tol=arb(2)**-40, abs_tol=arb(2)**-45, eval_limit=400000).real
    ctx.prec = 160
    return 48/pi**4*(v+plus(A('1e-20')))      # beyond t = 60 the integrand is at most 100 (1+t)^4 e^{-2t}

def upper(N, mu, a, d):
    """Phi(d) < d ?"""
    k2 = A(N+2)/18; H = 400/mu
    s1 = quadlog(lambda y: (-3*mu*y).exp()*(1-(-a*y).exp())/y, EPS, H)/q + plus(a*EPS/q) + plus((-3*mu*H).exp()/q)
    s2 = quadlog(lambda y: (-2*mu*y).exp(), EPS, H)/(4*pi) + plus(EPS) + plus((-2*mu*H).exp()/mu)
    M = lambda x: (mu*mu+k2*(s1+x*s2)).sqrt()
    b1 = quadlog(lambda y: (-(3*mu+a)*y).exp(), EPS, H)/(8*pi*q) + plus(EPS) + plus((-3*mu*H).exp()/mu)
    b2 = 2/(A(1).exp()*a)*(quadlog(lambda y: (-(2*mu+a/2)*y).exp(), EPS, H)/(4*pi) + plus(EPS) + plus((-2*mu*H).exp()/mu))/(8*pi)
    T = third_upper(N, mu, a, M(A(0)))
    Phi = (M(d)-mu)/(4*pi)+k2*(b1+d*b2)+T
    return bool(Phi < d), Phi, T, mu/(4*pi)+d

def lower(N, a1, a2, b, D, r1, r2, j):
    """F(D) > D ?"""
    k2 = A(N+2)/18; t0 = a1/a2; tp = t0/(1-4*pi*D/a1); dt = (tp-t0).max(4*pi*D*t0/a2); s0 = (1/a2**2).max(tp/a1**2); R1 = r1/D; R2 = r2/D
    ex = lambda c, y: (-c*y).exp()
    g = lambda c, y: (1-ex(c, y))/(4*pi*c*c*y)
    bC = lambda y: t0*(2*ex(b, y)-ex(2*b, y))*g(a1, y)-g(a2, y)
    # sign of b_C: positive up to y1 by hand (Section 12.1 of the paper), then on cells: positive up to ya, unknown on [ya, yb], negative from yb on
    y1 = A('0.2'); good = bool(1-t0-y1*(a2/3+2*t0*b*b/a1) > 0)
    y = y1; h = A('1.0005'); n = 0; ya = yb = None; sup = A(0)
    while bool(y < R1):
        z = arb((y*h).mid()); B = bC(arb((y.mid()+z.mid())/2, ((z.mid()-y.mid())/2)*A('1.001'))); n += 1
        if bool(B > 0): good &= ya is None
        elif bool(B < 0):
            if yb is None: yb = y
        else:
            good &= yb is None; sup = sup.max(abs(B).upper())
            if ya is None: ya = y
        y = z
    good &= ya is not None and yb is not None and bool(yb < R1)
    C = lambda y: 1/(4*pi*y)
    def body(small, sign):
        def f(y):
            m = (1-ex(b, y))**2; c3 = (C(y)+D)**3
            e = D*(y*y/2 if small else acb(2*s0))+dt*(1/(4*pi*a1)-g(a1, y))+m*((tp-t0)*g(a1, y)+tp*D/a1**2)
            return 4*pi*y*y*((C(y)**3-sign*(c3-C(y)**3))*bC(y)-c3*e)
        return f
    ys = arb((2*s0.sqrt()).mid())
    y0 = A('1e-12')                            # below y0 the integrand is at most (1/(16 pi^2 y)) 1.1 (|b_C| + e) <= .1 in absolute value
    good &= bool(ys < ya)
    X = quadlog(body(True, 1), y0, ys)+quadlog(body(False, 1), ys, ya)+quadlog(body(False, -1), ya, R1)+arb(0, 1)*y0/10
    X += arb(0, 1)*(2*(yb-ya)*4*pi*yb**2*((C(ya)+D)**3-C(ya)**3)*sup).upper()      # unknown sign on [ya, yb]
    I2 = D/a2**2*quadlog(lambda x: 4*pi*x*x*(1+1/(4*pi*x))**4, r1, r2)
    I3 = j*D/(A('0.99')*r2*a2**2)
    T = third_lower(N, a1, [(2, b), (-1, 2*b)])
    F = k2*(X-I2-I3)-tp*T
    return good and bool(tp < 1) and bool(D < a1/(4*pi)) and bool(F > D), F, T, (n, ya.str(5), yb.str(5)), a2*R2/100

conv = 128*pi**3/A('1.5').zeta()**(A(4)/3)
if __name__ == '__main__':
    P2 = {1: ('0.0367', '0.169', '0.00205'), 2: ('0.0426', '0.1834', '0.00233')}
    P1 = {1: ('0.2204', '5.78', '0.3106', '1.58e-5', '0.004', '0.8777'), 2: ('0.2695', '6.6477', '0.3447', '1.83e-5', '0.004', '0.8777')}
    s = lambda x: x.str(8)
    j = jconst(); print('j =', s(j)); ok = True
    for N in (1, 2):
        a = [A(x) for x in P2[N]]; r = upper(N, *a); ok &= r[0]
        print('N', N, 'upper bound', r[0], ' Phi(d) =', s(r[1]), '< d =', P2[N][2], ' third order', s(r[2]), ' D_2 =', s(r[3]))
        c = [A(x) for x in P1[N]]; l = lower(N, *c, j); ok &= l[0]
        print('N', N, 'lower bound', l[0], ' F(D_1) =', s(l[1]), '> D_1 =', P1[N][3], ' third order', s(l[2]), ' cells, sign change of b_C', l[3], ' a_2 R_2/100 =', s(l[4]))
        if N == 2: print('window for c:', s(conv*2*c[3]), s(conv*2*r[3]))
        w = upper(N, a[0], a[1], a[2]*A('0.97'))[0]; c[3] *= A('1.06'); v = lower(N, *c, j)[0]
        print('   false versions (d lowered by 3, D_1 raised by 6 per cent) must be refused:', w, v); ok &= not w and not v
    print('peak MB', round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)); print('RESULT ok' if ok else 'RESULT FAILED')
