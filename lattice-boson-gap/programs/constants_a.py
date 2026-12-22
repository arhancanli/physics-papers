# Program A: checks every line of table.txt with the interval arithmetic of mpmath (40 digits).
# usage: python3 -I constants_a.py table.txt      last line: RESULT A OK n of n   or   RESULT A REFUSED ...
import sys
from fractions import Fraction as Q
from mpmath import iv, mp
iv.dps = 40; mp.dps = 40
def num(s): q = Q(s); return iv.mpf(q.numerator)/q.denominator
def theta(x):                         # (sum over n of exp(-pi n^2/(2x)))^2, 0 < x < 1; |n| <= 60 and a bound for the tail
    q = iv.exp(-iv.pi/(2*x)); s = iv.mpf(1)
    for n in range(1, 61): s += 2*q**(n*n)
    return (s + iv.mpf([0, 1])*q**3000)**2
def falling(n, k):
    r = 1
    for i in range(k): r *= n-i
    return r
def finish(gam, a, phi):              # projected gap, gap for U = t = 1, gap for U = infinity
    band = (2-theta(1-phi))/(1-phi); s = (1+sum(x/(i+1) for i, x in enumerate(a)))/band
    return {'proj': gam, 'full': 1/(1/gam+s), 'hard': 1/s}
def two(phi, D):
    gp = theta(phi); gm = 2-gp; tau = gp/gm-1; gam = phi/2*(2-theta(2*phi))*(D-tau)/(gm*gp)
    if not gam.a > 0: return None
    return finish(gam, [2/phi+(2+4*phi)/gam, (1-phi)/gam], phi)
def sigma(phi):
    gp = theta(phi); tau = gp/(2-gp)-1; T = (1+tau)**4
    c = iv.mpf(max((n-iv.mpf(falling(n, 3))/(18*T)).b for n in range(0, 12)))
    return tau, 9*c*(tau+tau**2)+2*tau+3*tau**2+tau**3
def three(phi, D):
    tau, sig = sigma(phi); gam = phi**2/3*(2-theta(3*phi))*(D-sig)/((1+tau)*(2-theta(phi))**3)
    if not gam.a > 0: return None
    b = 1-phi
    return finish(gam, [iv.mpf(9)/5/phi+(iv.mpf(108)/5*phi+90*phi**2)/gam, b*(iv.mpf(18)/25/phi**2+(iv.mpf(216)/25+iv.mpf(72)/5*phi)/gam), b**2/gam], phi)
def ineq(name, a, b):                 # for all integers 0 <= n <= 400
    f = {'one': lambda n: a*falling(n, 4)+b*falling(n, 2)-falling(n, 3), 'two': lambda n: a*falling(n, 3)+b-n,
         'three': lambda n: a*falling(n, 6)+b*falling(n, 3)-falling(n, 3)*(n-1)*(n-2),
         'four': lambda n: a*falling(n, 6)+b*falling(n, 3)-falling(n, 3)*(n-2)}[name]
    return min(f(n) for n in range(401)) >= 0
def show(x): return mp.nstr(mp.mpf(x), 8)
good = bad = 0
for line in open(sys.argv[1]):
    w = line.split('#')[0].split()
    if not w: continue
    k = w[0]; info = ''
    if k in ('two', 'three'):
        r = (two if k == 'two' else three)(num(w[1]), num(w[2])); ok = r is not None and r[w[3]].a >= num(w[4]).b; info = show(r[w[3]].a) if r else 'no bound'
    elif k == 'tau<': x = theta(num(w[1])); x = x/(2-x)-1; ok = x.b < num(w[2]).a; info = show(x.b)
    elif k == 'sig<': x = sigma(num(w[1]))[1]; ok = x.b < num(w[2]).a and x.b < num('0.05205').a; info = show(x.b)
    elif k == 'low>': x = 2-theta(num(w[1])); ok = x.a > num(w[2]).b; info = show(x.a)
    elif k == 'eps': d = num(w[2])*iv.exp(-iv.pi/2); x = 2*d/(1-d); ok = x.b < num(w[1]).a; info = show(x.b)
    elif k == 'ineq': ok = ineq(w[1], Q(w[2]), Q(w[3])); info = 'n <= 400'
    else: ok = False; info = 'unknown line'
    good += ok; bad += not ok; print('ok     ' if ok else 'REFUSED', ' '.join(w), '|', info)
print('RESULT A', 'OK %d of %d' % (good, good+bad) if not bad else 'REFUSED %d of %d' % (bad, good+bad))
sys.exit(bool(bad))
