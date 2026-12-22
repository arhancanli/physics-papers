# Condition (C) of the paper, program B.  Same inequality as condensate_ball.py, other means, no common code:
# the law of eps is the exact integer convolution of a one-dimensional distribution function that is rounded up
# (mpmath, 50 digits), square roots are integer square roots, all sums are sums of integers.  No numpy, no Arb.
# usage: condensate_integer.py [control]
import os, sys
from fractions import Fraction as F
from math import isqrt, sqrt
import mpmath as mp
mp.mp.dps = 50; SC = 2**60; MESH = {3: 6000, 2: 90000}; ONE = 10**24
HERE = os.path.dirname(os.path.abspath(__file__))

def law(d):
    """list of (i, weight): weight/ONE^d is the probability that eps/(4/M) lies in the bin with lowest index i"""
    M = MESH[d]
    # P(2-2cos q < 4j/M) = (2/pi) asin sqrt(j/M) for q uniform in [0,pi].  Rounded UP: the discrete variable is
    # stochastically smaller than the true one, and all integrands below decrease in eps.
    C = [0] + [int(mp.ceil(ONE*2*mp.asin(mp.sqrt(mp.mpf(j)/M))/mp.pi)) + 1 for j in range(1, M)] + [ONE]
    P = [C[j+1]-C[j] for j in range(M)]; assert min(P) >= 0 and sum(P) == ONE
    nb = (96*d + 7)//8 + 1; X = int.from_bytes(b''.join(p.to_bytes(nb, 'little') for p in P), 'little'); Y = X
    for _ in range(d-1): Y = Y*X
    n = d*(M-1) + 1; by = Y.to_bytes(nb*(n+1), 'little'); W = [int.from_bytes(by[i*nb:(i+1)*nb], 'little') for i in range(n)]
    assert sum(W) == ONE**d
    # index 0 is treated apart (cell at the origin).  C[1] exceeds the true value by less than 2 units, so at most
    # 2 d ONE^(d-1) units of W[0] belong to index 1 or higher; they are added to index 1.
    W[1] += 2*d*ONE**(d-1)
    out = []; last = -1
    for i in range(1, n):                       # merge bins, keep the lowest index
        k = int(sqrt(i/n)*2500)
        if k != last: out.append([i, 0]); last = k
        out[-1][1] += W[i]
    # origin cell [0,h]^d with 4 sin^2(h/2) = 4/M; eps >= 0.999 q^2 there; INT 1/|q| over the cell
    h = 2*mp.asin(1/mp.sqrt(M)); w0 = (h/mp.pi)**d
    I = (mp.pi/2*mp.mpf(3)/2*h*h if d == 3 else 2*mp.asinh(1)*h)/mp.pi**d/mp.sqrt(mp.mpf('0.999'))
    return out, F(int(mp.ceil(w0*ONE)), ONE), F(int(mp.ceil(I*ONE)), ONE)
LAW = {}
def up(x): return -((-x.numerator*SC)//x.denominator)       # ceiling of x*SC
def root(i): return isqrt(i*SC) + 1                          # upper bound of sqrt(i/SC)*SC

def left_side(d, cc, cm, minus, need, l):                    # lower bound; Theta = l/1024
    M = MESH[d]; W, w0, I0 = LAW[d]; c = up(cc); m = up(cm); S = 0
    for i, w in W:
        a = l*M - 4096*i
        if a <= 0: break
        t = root(c - ((-m*M)//(4*i))) - minus*SC
        if t > 0: S += w*a*t
    INT = F(S, ONE**d*1024*M*SC) + F(l, 1024)*(F(root(c), SC)*w0 + F(root(m), SC)*I0)
    return F(l, 1024)*need - INT/2

def choose(d, cc, cm, minus, need):                          # floating point; any Theta is allowed
    M = MESH[d]; s = 0.0
    for i, w in LAW[d][0]:
        s += (w/ONE**d)*max(0, sqrt(cc + cm*M/(4*i)) - minus)/2
        if s >= need: return max(1, int(4096*i/M))
    return int(1024*min(1e6, 4*d + (4*d+2)*(1+need)/(need-s)))

def verify(d, g0, cc, cm, minus, need, kin):
    n = 400; pts = [g0 + (1-g0)*F(i, n) for i in range(n+1)]; todo = [(pts[i], pts[i+1], 0) for i in range(n)]
    worst = None; ratio = None; cnt = 0
    while todo:
        a, b, dep = todo.pop(); cnt += 1; best = None; assert cc(b) > 0 and cm(b) > 0
        for l in (choose(d, float(cc(b)), float(cm(b)), minus, float(need)), 4096*d, 8192*d):
            v = left_side(d, cc(b), cm(b), minus, need, l) - kin*(1-a)
            if v > 0: best = (v, v*1024/l); break
        if best is None:
            if dep == 4: return False, cnt, float(a), 0
            todo += [(a+(b-a)*F(i, 4), a+(b-a)*F(i+1, 4), dep+1) for i in range(4)]; continue
        worst = best[0] if worst is None else min(worst, best[0]); ratio = best[1] if ratio is None else min(ratio, best[1])
    return True, cnt, float(worst), float(ratio)

def density(d, U, rho, s):
    U, rh, s = F(U), F(rho), F(s); mu1 = U*(rh+1) if rh >= 1 else 2*U*rh
    g0 = F(0) if rh >= 1 else max(F(0), 1 - U*rh/(4*d)); m0 = mu1 - 2*d*(1-g0)
    if m0 < 0: return False, 0, None, 0                 # hypothesis of condition (C): m >= 0 at g0, hence on [g0,1]
    return verify(d, g0, lambda g: g/s, lambda g: g/s*(mu1-2*d*(1-g)), 1, rh*(1-s), 2*d*rh) + (float(m0),)

def uniform(d, u, K, s):
    K = int(K); s = F(s); uu = F(u)*(1+F(1, K))**2
    m0 = F(u)*(K+1)**2 - 2*d                                 # least value of m(0) for rho >= K
    if m0 < 0: return False, 0, None, 0
    return verify(d, F(0), lambda g: g/(s*K*K), lambda g: g*uu/s, 0, 1-s, F(2*d)) + (float(m0),)

if __name__ == '__main__':
    control = 'control' in sys.argv[1:]; ok = True; refused = 0; asked = 0
    for d in (2, 3): LAW[d] = law(d)
    for line in open(os.path.join(HERE, 'cases.txt')):
        t = line.split('#')[0].split()
        if not t or (t[0] == 'control') != control: continue
        r = (uniform if t[0] == 'uniform' else density)(int(t[1]), *t[2:]); asked += 1
        if r[0]: print(*t, ' certified, m(g0) >= %.3g, intervals' % (r[4]*(1-1e-3)), r[1], ' least margin %.1e' % r[2], ' margin/Theta %.1e' % r[3], flush=True)
        else: print(*t, ' not certified,', 'm(g0) < 0' if r[2] is None else 'fails near g = %.3f' % r[2], flush=True)
        ok &= r[0]; refused += not r[0]
    if control:
        print('REFUSED' if refused == asked else 'CONTROL ACCEPTED'); sys.exit(1 if refused == asked else 0)
    print('RESULT condensate_integer', 'all %d cases certified' % asked if ok else 'FAILED'); sys.exit(0 if ok else 1)
