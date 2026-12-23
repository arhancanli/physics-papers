# Program 1: verifies a claims file with ball arithmetic (Arb through python-flint).   usage: prog1.py claims.txt [n]
# (1) growth constant of the 4x4 layers: colourings as 32-bit words, exact integers (Collatz-Wielandt);
# (2) J(c): the innermost integral in closed form, corner sums over an n x n grid in the two others (Section 5);
# (3) the final inequality.
import sys, resource
from fractions import Fraction as Q
import numpy as np
from flint import arb, ctx
ctx.prec = 80
class Refused(Exception): pass
def need(ok, why):
    if not ok: raise Refused(why)
def mem():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    m = m if sys.platform == 'darwin' else m*1024
    need(m < 600e6, 'memory above 600 MB'); return m/1e6
B = lambda x: arb(x.numerator)/x.denominator                       # rational -> ball
show = lambda x, d=9: x.str(d, radius=False)

def read(name):
    one, rows = {}, []
    for line in open(name):
        w = line.split('#')[0].split()
        if not w: continue
        if w[0] in ('c', 'lambda', 'J'):
            need(len(w) == 2 and w[0] not in one, 'bad or repeated line: ' + line.strip()); one[w[0]] = Q(w[1])
        else:
            need(w[0] in ('sharp', 'gauss') and len(w) == 3, 'bad line: ' + line.strip()); rows.append((w[0], Q(w[1]), Q(w[2])))
    need(set(one) == {'c', 'lambda', 'J'} and rows, 'incomplete file')
    need(0 < one['c'] < 1 and all(0 < k <= 4 and a > 0 for _, k, a in rows), 'value outside the allowed range')
    return one, rows

def layers(lam):
    # a proper 3-colouring of the 4x4 torus is coded with two bits per site, colours 1,2,3
    states = [()]
    for i in range(16):
        r, s = divmod(i, 4)
        ok = lambda t, c: not (s and t[i-1] == c) and not (r and t[i-4] == c) and not (s == 3 and t[i-3] == c) and not (r == 3 and t[i-12] == c)
        states = [t + (c,) for t in states for c in (1, 2, 3) if ok(t, c)]
    w = np.array([sum(c << 2*i for i, c in enumerate(t)) for t in states], dtype=np.int64); N = len(w)
    low = 0x55555555
    rows = []
    for a in w:                                                     # two layers fit if no site has the same code in both
        d = w ^ a; rows.append(np.flatnonzero(((d | (d >> 1)) & low) == low))
    x = np.ones(N)
    for _ in range(80):
        x = np.array([x[r].sum() for r in rows]); x /= x.max()
    y = [max(1, int(v*2**40)) for v in x]; yy = np.array(y, dtype=np.int64)   # row sums stay below 2970*2^40 < 2^63
    sums = [int(yy[r].sum()) for r in rows]
    hi, lo = max(Q(s, v) for s, v in zip(sums, y)), min(Q(s, v) for s, v in zip(sums, y))
    print('layers: %d colourings, growth constant in [%.9f, %.9f]' % (N, lo, hi))
    need(hi <= lam, 'growth constant not below the claim')

def integral(c, claim, n):
    cc = B(c); pi = arb.pi()
    ys = [(pi*(i*i)/(n*n)).cos() for i in range(n+1)]
    def inner(a, b):                                                # (1/pi) int_0^pi F_+ dq1 at cos q2 = a, cos q3 = b, as a ball; 0 only if F <= 0
        s = a+b; A = 12-4*a*b; C = 4*s
        top = 4+s-3*cc*(A-C); bot = 2+s-3*cc*(A+C)                  # sign of F at q1 = 0 and at q1 = pi
        if top <= 0: return None
        need(top > 0, 'undecided sign (1)')
        if bot >= 0: tau = pi; t = None
        else:
            need(bot < 0, 'undecided sign (2)'); t = (top/(-bot)).sqrt(); tau = 2*t.atan()
        if abs(C) < 1e-6:                                           # upper end from A-|C|, lower end from A+|C|
            z = (3+s)*tau + tau.sin(); r = (z/(A-abs(C))).union(z/(A+abs(C)))
        else:
            need(A > abs(C), 'undecided sign (3)')
            u = (A*A-C*C).sqrt()
            g = tau/u if t is None else 2/u*(((A+C)/(A-C)).sqrt()*t).atan()
            r = (3+s+A/C)*g - tau/C
        return (r/3-cc*tau)/pi
    up = lo = arb(0); cells = 0
    val = {}
    for i in range(n+1):                                            # j <= i, symmetric; F_+ falls in every variable, so stop at the first zero
        for j in range(i+1):
            if i == 0: continue
            v = inner(ys[i], ys[j]); cells += 1
            if v is None: break
            m = 1 if i == j else 2
            if i < n: up += v*(m*(2*i+1)*(2*j+1))
            if j >= 1: lo += v*(m*(2*i-1)*(2*j-1))
        if i % 200 == 0: mem()
    d = pi/(n*n); up = up/n**4 + d/(9*(1-(1-d.cos())))              # last term: Lemma 5.1 (2), cells next to the singular line
    lo = lo/n**4
    print('integral: n = %d, %d values, J in [%s, %s]' % (n, cells, show(lo.lower()), show(up.upper())))
    need(up <= B(claim), 'J not below the claim')

def final(kind, K, a, one):
    k = B(K); P = B(one['lambda']).log()/16
    eta = (arb(2).log()/2 + 9*k/2 + 3*(k/2).cosh().log() - P)/(6*k)
    v = k.exp()-1; e = eta
    need(e > Q(1, 3).numerator/arb(3), 'entropy bound useless')
    D = 3/(2*k) if kind == 'gauss' else 3*(1-e)/2 + 3/(2*v)*((1-e)+e/(1+v)) + 3/(3+v)*(-(1-e)/4+e/(2*(1+v)))
    low = (arb(3)/2 - 18*B(one['c'])*(1-e))/2 - D*B(one['J'])
    print('%s K = %s: eta >= %s, D <= %s, a >= %s' % (kind, K, show(e.lower(), 10), show(D.upper(), 10), show(low.lower(), 9)))
    need(low >= B(a), 'atom not above the claim for K = %s' % K)

try:
    one, rows = read(sys.argv[1])
    for r in rows: final(*r, one)
    layers(one['lambda']); integral(one['c'], one['J'], int(sys.argv[2]) if len(sys.argv) > 2 else 2000)
    print('RESULT program 1: ALL CLAIMS VERIFIED (peak memory %.0f MB)' % mem())
except Refused as x: print('RESULT program 1: REFUSED,', x); sys.exit(1)
except (ValueError, ZeroDivisionError, OSError) as x: print('RESULT program 1: REFUSED, unreadable input:', x); sys.exit(1)
