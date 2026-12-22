# Condition (C) of the paper, program A.
# For every g in [g0,1] a number Theta>0 is found with
#     Theta rho (1-s) - INT (Theta-eps)_+ b_g(eps) - 2 d rho (1-g) > 0,
# where INT is the mean over the Brillouin zone and b_g(eps) = (1/2)( sqrt((g/s)(1+m(g)/eps)) - 1 )_+ .
# Method: cells of the zone with integer counts, lower corner of every cell, sums in ball arithmetic (Arb), bisection in g.
# usage: condensate_ball.py [control]
import os, sys
import numpy as np
from fractions import Fraction
from flint import arb, fmpq, ctx
ctx.prec = 80
HERE = os.path.dirname(os.path.abspath(__file__))
def Q(s): f = Fraction(s); return arb(fmpq(f.numerator, f.denominator))

def cells(d, N, K):
    """The zone [0,pi]^d is cut into N^d cells.  Bin j holds the cells whose lower corner has sqrt(eps/4d) >= j/K
    (pushed down by 1e-6 against rounding).  The cell at the origin is left out."""
    c = (2 - 2*np.cos(np.arange(N)*np.pi/N))/(4*d); H = np.zeros(K+1, dtype=np.int64)
    def add(e, mult):
        i = np.floor(np.sqrt(e)*K - 1e-6).astype(np.int64)
        H[:] += np.bincount(i, weights=mult, minlength=K+1).astype(np.int64)
    if d == 2:
        for i in range(N):
            j = np.arange(i, N); m = np.where(j == i, 1, 2)
            if i == 0: j, m = j[1:], m[1:]
            if j.size: add(c[i]+c[j], m)
    else:
        J, L = np.triu_indices(N)
        for i in range(N):
            k = J >= i; j, l = J[k], L[k]
            m = np.where((j == i) & (l == i), 1, np.where((j == i) | (l == j), 3, 6))
            if i == 0: k = (j+l) > 0; j, l, m = j[k], l[k], m[k]
            add(c[i]+c[j]+c[l], m)
    assert H.sum() == N**d - 1
    nz = np.nonzero(H)[0]; assert nz[0] > 0
    return nz, H[nz]

class Zone:
    def __init__(z, d, N, K=3000):
        nz, h = cells(d, N, K); z.d = d
        z.w = [arb(int(x))/arb(N)**d for x in h]; z.e = [arb(4*d)*(arb(int(j))/K)**2 for j in nz]
        z.wf = h/float(N)**d; z.ef = 4*d*(nz/K)**2
        # origin cell [0,h]^d, h=pi/N<0.01: eps >= 0.99 q^2 there, and INT 1/|q| is at most the integral over the part
        # of the ball of radius sqrt(d) h in one orthant
        hh = arb.pi()/N; z.w0 = 1/arb(N)**d
        z.i0 = ((arb.pi()/2)*(3*hh*hh/2) if d == 3 else (arb.pi()/2)*arb(2).sqrt()*hh)/arb.pi()**d/arb('0.99').sqrt()
ZONES = {}
def zone(d, rho):
    key = (d, 3000 if d == 2 else 900 if (rho < .05 or rho == 1) else 420)
    if key not in ZONES: ZONES[key] = Zone(*key)
    return ZONES[key]

def left_side(z, cc, cm, minus, need, Th):
    """lower bound of Theta*need - INT (Theta-eps)_+ (sqrt(cc+cm/eps)-minus)_+ /2 ;  cc, cm >= 0, so the integrand decreases in eps"""
    Th = arb(Th); S = arb(0)
    for w, e in zip(z.w, z.e):
        r = Th - e
        if r <= 0: break
        t = (cc + cm/e).sqrt() - minus
        if t <= 0: continue
        S += w*arb(r.abs_upper())*arb(t.abs_upper())
    return Th*need - (S + Th*(cc.sqrt()*z.w0 + cm.sqrt()*z.i0))/2

def choose(z, cc, cm, minus, need):       # floating point; any Theta is allowed, so nothing has to be proved here
    b = np.maximum(0, np.sqrt(cc + cm/z.ef) - minus)/2; cum = np.cumsum(z.wf*b)
    if cum[-1] < need: return min(1e6, 4*z.d + (4*z.d+2)*(1+need)/(need-cum[-1]))
    return float(z.ef[np.searchsorted(cum, need)])

def run(z, g0, f_cc, f_cm, minus, need, kin):
    """bisection in g: on [a,b] use b_g at g=b (b_g increases with g) and the kinetic room at g=a"""
    todo = [(g0, 1.0)]; n = 0; worst = 9e9; ratio = 9e9
    while todo:
        a, b = todo.pop(); n += 1
        cc, cm = f_cc(arb(b)), f_cm(arb(b)); assert cc > 0 and cm > 0
        Th = choose(z, float(cc), float(cm), minus, float(need))
        v = left_side(z, cc, cm, minus, need, Th) - kin*(1-arb(a))
        if v > 0: worst = min(worst, float(v.lower())); ratio = min(ratio, float(v.lower())/Th); continue
        if b-a < 2e-5 or n > 40000: return False, n, (a, b), 0
        c = (a+b)/2; todo += [(c, b), (a, c)]
    return True, n, worst, ratio

def density(d, U, rho, s):
    r = float(Fraction(rho)); z = zone(d, r); U, rh, s = Q(U), Q(rho), Q(s)
    mu1 = U*(rh+1) if r >= 1 else 2*U*rh
    g0 = 0.0 if r >= 1 else max(0.0, float((1-U*rh/(4*d)).lower()) - 1e-9)
    m0 = mu1 - 2*d*(1-arb(g0))                                    # hypothesis of condition (C): m >= 0 at g0, hence on [g0,1]
    if not m0 >= 0: return False, 0, None, 0
    return run(z, g0, lambda g: g/s, lambda g: g/s*(mu1-2*d*(1-g)), 1, rh*(1-s), 2*d*rh) + (float(m0.lower()),)

def uniform(d, u, K, s):
    z = zone(d, float(K)); K = int(K); s = Q(s); uu = Q(u)*(1+arb(1)/K)**2
    m0 = Q(u)*(K+1)**2 - 2*d                                      # least value of m(0) for rho >= K
    if not m0 >= 0: return False, 0, None, 0
    return run(z, 0.0, lambda g: g/(s*K*K), lambda g: g*uu/s, 0, 1-s, arb(2*d)) + (float(m0.lower()),)

if __name__ == '__main__':
    control = 'control' in sys.argv[1:]; ok = True; refused = 0; asked = 0
    for line in open(os.path.join(HERE, 'cases.txt')):
        t = line.split('#')[0].split()
        if not t or (t[0] == 'control') != control: continue
        r = (uniform if t[0] == 'uniform' else density)(int(t[1]), *t[2:]); asked += 1
        if r[0]: print(*t, ' certified, m(g0) >= %.3g, intervals' % (r[4]*(1-1e-3)), r[1], ' least margin %.1e' % r[2], ' margin/Theta %.1e' % r[3], flush=True)
        else: print(*t, ' not certified,', 'm(g0) < 0' if r[2] is None else 'fails near g = %.3f' % r[2][0], flush=True)
        ok &= r[0]; refused += not r[0]
    if control:
        print('REFUSED' if refused == asked else 'CONTROL ACCEPTED'); sys.exit(1 if refused == asked else 0)
    print('RESULT condensate_ball', 'all %d cases certified' % asked if ok else 'FAILED'); sys.exit(0 if ok else 1)
