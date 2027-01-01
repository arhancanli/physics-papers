# One-variable proof of the two thresholds, outward rounded interval arithmetic (mpmath.iv). See paper, Lemma 3.
# R(t) = t^2 e^{-2(t-1)p} E((2t-1)L)/E(L),  E(x)=(1-e^{-x})/x, p=L/(e^L-1), L=ln(1+r), t=k/k0.  Claim A: R<=1 for all t>0.
# H(t) = R(t) (t+1)^2/(4t).                                                                   Claim B: H<=1 for all t>0.
import sys
from mpmath import iv, mpf
iv.dps = 25
one = iv.mpf(1)
def pt(x): return iv.mpf(x)
def E(x):                       # x a thin interval, may be 0
    if abs(float(x.mid)) < 1e-3:  # alternating series with remainder
        return one - x/2 + x**2/6 - x**3/24 + x**4*iv.mpf([0, 1])/100
    return (one - iv.exp(-x))/x
def m(x):                       # mean of z on [0,1] with weight e^{-xz}; decreasing in x
    if abs(float(x.mid)) < 1e-2:
        return one/2 - x/12 + x**3*iv.mpf([-1, 1])/700 + iv.mpf([-1, 1])*abs(x)**3/700
    return one/x - one/(iv.exp(x) - 1)
def v(x):                       # variance, decreasing in |x|
    if abs(float(x.mid)) < 1e-2:
        return one/12
    return one/x**2 - iv.exp(x)/(iv.exp(x) - 1)**2
def check(r, shape, verbose=True):
    L = iv.log(1 + pt(r)); p = L/pt(r)
    def lnF(t):
        t = pt(t); a = 2*iv.log(t) - 2*(t-1)*p + iv.log(E((2*t-1)*L)/E(L))
        return a + (2*iv.log(t+1) - iv.log(4*t) if shape else 0)
    def up1(a, b):              # upper bound of (ln F)' on [a,b]
        s = (one/pt(a) + 2/(pt(a)+1)) if shape else 2/pt(a)
        return s - 2*p - 2*L*m((2*pt(b)-1)*L)
    def up2(a, b):              # upper bound of (ln F)'' on [a,b], a > 1/2
        s = (one/pt(b)**2 + 2/(pt(b)+1)**2) if shape else 2/pt(b)**2
        return -s + 4*L**2*v((2*pt(a)-1)*L)
    for i in range(20, 1000):    # a plain point where F > 1 refuses the claim
        x = lnF(i/200.)
        if x.a > 0: return False, 'F > 1 at t = %.3f: ln F = %.2e' % (i/200., float(x.a))
    # 1. neighbourhood of t=1, where F=1 and F'=0 exactly
    c = None
    for e in (.2, .1, .05, .03, .02, .01, .005, .002, .001, .0005):
        if up2(1-e, 1+e).b < 0: c = e; break
    if c is None: return False, 'second derivative at t=1 is not negative'
    # 2. near zero: ln F <= 2 ln b + 2p + ln(E(-L)/E(L)) (shape: one factor t less, (1+b)^2/4)
    b0 = .02; z = (iv.log(pt(b0)) + 2*iv.log(1+pt(b0)) - iv.log(pt(4)) if shape else 2*iv.log(pt(b0))) + 2*p + iv.log(E(-L)/E(L))
    if not z.b < 0: return False, 'near zero'
    # 3. far: decreasing for t >= T
    T = 64.
    if not ((3 if shape else 2)/pt(T) - 2*p).b < 0: return False, 'far'
    # 4. adaptive in between
    n = 0; worst = -99.; at = 0
    st = [(b0, 1-c), (1+c, T)]
    while st:
        a, b = st.pop(); n += 1
        if n > 200000: return False, 'too many pieces'
        la = lnF(a); d = up1(a, b); hi = la.b if d.b <= 0 else (la + (pt(b)-pt(a))*d).b
        if la.a > 0: return False, 'F > 1 at t = %.6f (ln F = %.3e)' % (a, float(la.a))
        if hi < 0:
            if abs(a-1) > .1 and float(la.b) > worst: worst = float(la.b); at = a
            continue
        if b-a < 1e-12: return False, 'undecided at %.9f' % a
        h = (a+b)/2; st += [(h, b), (a, h)]
    return True, 'pieces %d, neighbourhood %.4f, best competitor ln F = %.2e at t = %.3f' % (n, c, worst, at)
if __name__ == '__main__':
    import math, resource
    def fl(r, shape):           # floating scan for the thresholds
        L = math.log(1+r); p = L/r; best = -9; 
        for i in range(1, 4000):
            t = i/200.; 
            if abs(t-1) < .02: continue
            x = (2*t-1)*L; e = (1-math.exp(-x))/x if abs(x) > 1e-9 else 1.
            f = 2*math.log(t) - 2*(t-1)*p + math.log(e*L/(1-math.exp(-L))) + (2*math.log(t+1)-math.log(4*t) if shape else 0)
            if f > best: best = f; bt = t
        return best, bt
    for shape in (0, 1):
        lo, hi = 1., 60.
        for _ in range(50):
            mid = (lo+hi)/2
            if fl(mid, shape)[0] <= 0: lo = mid
            else: hi = mid
        print('claim', 'AB'[shape], 'threshold (floating scan) r =', round(lo, 5), 'competitor t =', fl(lo, shape)[1], flush=True)
        for d in (-.001, .001, 1.):   # the last two must be refused
            r = '%.3f' % (math.floor(lo*1000)/1000 + (0 if d < 0 else d))
            print('   r =', r, check(r, shape), flush=True)
    print('peak MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
