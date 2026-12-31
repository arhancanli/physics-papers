# The constants of Section 6 for K = 100, b = 1, a = 1/2500, beta = 0.99 (exact rational numbers), the inequalities used between them, and the size of
# ln(1/gamma_0) that the proof needs at least.  ESTIMATE: constants that the preprint does not compute are left out.   usage: python scales.py
from fractions import Fraction as F
from math import log
import sys
ok = True
def constants(K, b, a, factor=F(1, 30)):
    CI = 300*K*K; M0 = 32*(1+b)*CI/a; P = factor*K*M0; return CI, M0, P, P*M0
def conditions(K, b, a, be, CI, M0, P):          # exponents x of eps^(x L); every line is used in Section 6
    D = F(K, 4)/P; e0 = 30/M0; tmax = 100*K/M0; tmin = (1+b)*CI/M0 + 1/P
    return {'I and N_0 lie in J_1: 20 K^2 <= p': 20*K*K <= P,
            'first rotation: 15/M0 - (K/4)/p >= 7/M0': 15/M0 - D >= 7/M0,
            'random term smaller than the separation: 100K/M0 - (K/4)/p >= 90K/M0': tmax - D >= 90*K/M0,
            'far outside labels: 3/(8K) >= 2 (K/4)/p': F(3, 8*K) >= 2*D,
            'separation of the outside labels: K/4 - 5aK^2 >= 4': F(K, 4) - 5*a*K*K >= 4,
            'window for the random term: tmin <= a/16': tmin <= a/16,
            'window is not empty: tmax < tmin': tmax < tmin,
            'metaspins inside N_0: 15/M0 - 5aK^2/p >= 8/M0': 15/M0 - 5*a*K*K/P >= 8/M0,
            'labels: a beta/4 >= 1/p': a*be/4 >= 1/P, 'dropped terms: p >= 8': P >= 8,
            'metaspin gaps: 3p/(8K) >= 4a': 3*P/(8*K) >= 4*a, 'M >= 8': P*M0 >= 8}
K, b, a, be = 100, 1, F(1, 2500), F(99, 100); CI, M0, P, M = constants(K, b, a); assert a < F(1, 24*K)
for n, v in conditions(K, b, a, be, CI, M0, P).items(): ok &= v; print(('ok    ' if v else 'FAIL  ') + n)
for n, v in (('C_I', CI), ('M0', M0), ('p', P), ('M = p M0', M), ("separation D' = eps^(x L), x", F(K, 4)/P), ('coupling of the core e_0, x', 30/M0), ('random term at most, x', 100*K/M0), ('random term at least, x', (1+b)*CI/M0 + 1/P), ('a/16', a/16), ('a', a)): print('%-34s %.3g' % (n, float(v)))
n = 0
while 30*F(3, 2)**n/M0 < 4: n += 1
le = 2*K*P; print('rotations needed                   %d' % n); print('ln(1/eps), if exp(K L) histories are beaten: 2Kp = %.2g' % float(le)); print('ln(1/gamma_0) = p ln(1/eps) at least %.2g' % float(P*le)); print('alpha at most ln(257/256)/ln(2+400KM) = %.2g' % (log(257/256)/log(2+400*K*float(M))))
for name, f in (('p ten times smaller', F(1, 300)), ('p thirty thousand times smaller', F(1, 900000))):
    c = constants(K, b, a, f); v = [n for n, x in conditions(K, b, a, be, *c[:3]).items() if not x]; ok &= bool(v); print('CONTROL %s: %d conditions fail: %s' % (name, len(v), 'refused' if v else 'ACCEPTED'))
c = conditions(K, b, F(1, 100), be, *constants(K, b, F(1, 100))[:3]); v = [n for n, x in c.items() if not x]; ok &= bool(v); print('CONTROL a = 1/100, larger than 1/(24K): %d conditions fail: %s' % (len(v), 'refused' if v else 'ACCEPTED'))
print('RESULT ok' if ok else 'RESULT FAILED'); sys.exit(0 if ok else 1)
