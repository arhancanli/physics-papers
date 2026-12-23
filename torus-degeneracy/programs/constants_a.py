# Program A: checks every line of table.txt with the interval arithmetic of mpmath (40 digits).
# usage: python3 -I constants_a.py table.txt      last line: RESULT A OK n of n   or   RESULT A REFUSED ...
import sys
from fractions import Fraction as Q
from mpmath import iv, mp
iv.dps = 40; mp.dps = 40
def num(s): q = Q(s); return iv.mpf(q.numerator)/q.denominator
def gauss(t):                         # sum over all integers n of exp(-pi t n^2), t >= 1/10; |n| <= 60 and a bound for the tail
    q = iv.exp(-iv.pi*t); s = iv.mpf(1)
    for n in range(1, 61): s += 2*q**(n*n)
    return s + iv.mpf([0, 1])*q**3000
def theta(x): return gauss(1/(2*x))**2
def zeta(j, s): return gauss(s/j)**2-1            # sum over the nonzero vectors g of the L x L torus of exp(-pi phi |g|^2/j), s = phi L^2
def tau(phi): t = theta(phi); return t/(2-t)-1
def lens(s, D, mu):                               # Theorem 2.4; None if its condition on mu is not certified
    z2, z4 = zeta(2, s), zeta(4, s); T = gauss(mu*s)**2
    if not (iv.mpf(3)/(4*(1+mu))+32*mu*(1+z4)/(3*iv.e*(1-z2))).b <= 1: return None
    return 1-z4-3*T*(1-D)/2-64*(1+z2)*mu/(3+8*mu)
def dev(phi, L): s = phi*L*L; return (1+zeta(2, s))*iv.exp(-iv.pi*L/8)/(2-theta(2*phi))+zeta(8, s)/(2-theta(phi))
def gap(phi, L, DT):                              # Theorem 2.3
    s = phi*L*L; t = tau(phi); top = DT-(1+zeta(4, s))*t; d = dev(phi, L)
    if not (top.a > 0 and (2-theta(2*phi)).a > 0 and d.b < 1): return None
    g = phi/2*(2-theta(2*phi))*top/(theta(phi)*(2-theta(phi))); p = phi*(1-d); q = phi*(1+d); band = (2-theta(1-phi))/(1-phi)
    a1 = 2/p+(2*q/p+4*q)/g; a2 = (1-p)/g; r = (1+a1+a2/2)/band
    return {'proj': g, 'full': 1/(1/g+r), 'hard': 1/r}
def show(x): return mp.nstr(mp.mpf(x), 8)
good = bad = 0
for line in open(sys.argv[1]):
    w = line.split('#')[0].split()
    if not w: continue
    k = w[0]; ok = False; info = 'no bound'; v = [num(x) if x[0].isdigit() else x for x in w[1:]]
    if k == 'torus': r = gap(v[0], v[1], v[2]); r = r and r[v[3]]
    elif k == 'plane': d = lens(v[0]*v[1]**2, v[2], v[3]); r = d and gap(v[0], v[1], iv.mpf(d.a)); r = r and r[v[4]]
    elif k == 'lens': r = lens(v[0], v[1], v[2])
    elif k == 'low>': r = 2-theta(v[0])
    elif k == 'side>': r = iv.pi*v[0]*v[1]**2/v[2]**2         # >= 1 means  L >= C sqrt(2) magnetic lengths
    elif k == 'tau<': r = -tau(v[0])
    elif k == 'dev<': r = -dev(v[0], v[1])
    elif k == 'devall<': r = -((1+zeta(2, v[2]))*iv.exp(-iv.pi*v[1]/8)/(2-theta(2*v[0]))+zeta(8, v[2])/(2-theta(v[0])))
    elif k == 'tauall<': r = -(1+zeta(4, v[1]))*tau(v[0])
    else: r = None; info = 'unknown line'
    if r is not None:
        if k[-1] == '<': ok = (-r).b < v[-1].a; info = show((-r).b)
        elif k == 'low>': ok = r.a > v[-1].b; info = show(r.a)
        else: ok = r.a >= (iv.mpf(1) if k == 'side>' else v[-1]).b; info = show(r.a)
    good += ok; bad += not ok; print('ok     ' if ok else 'REFUSED', ' '.join(w), '|', info)
print('RESULT A', 'OK %d of %d' % (good, good+bad) if not bad else 'REFUSED %d of %d' % (bad, good+bad))
sys.exit(bool(bad))
