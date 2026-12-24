# Certificate 2, a separate method for the same two numbers.
# (1) J: every cos p_j is rounded UP to a multiple of 1/M; the law of the sum comes from two convolutions; the integrand increases.
#     The region {1-C small} is bounded by the integral of 1/|p| over a ball. Floating point; margin about 2e-3.
# (2) S0 by bit operations and integers only (power iteration that keeps all symmetries of the cube exactly).
import sys, math
import numpy as np
from fractions import Fraction as F
ctl = len(sys.argv) > 1 and sys.argv[1] == 'control'
JMAX, SMIN = (0.349, F(1101, 1000)) if ctl else (0.355, F(11, 10))
M = 4000; k = np.arange(-M, M+1)
P = np.zeros(2*M+1); P[1:] = (np.arccos((k[1:]-1)/M) - np.arccos(k[1:]/M))/math.pi     # mass of ((k-1)/M, k/M]
P2 = np.convolve(P, P); P3 = np.convolve(P2, P); s = np.arange(-3*M, 3*M+1)/(3*M)
d = 0.0015; ok = (s > 0) & (s <= 1-d)
J = float((P3[ok]*s[ok]*np.sqrt((1+s[ok])/(1-s[ok]))).sum())*(1+1e-9)
J += math.sqrt(3)*1.5*math.pi**2*(d+1/M)/(4*math.pi)                                   # the true C there is >= s-1/M
okJ = J < JMAX
print('J <= %.6f, below %.3f: %s' % (J, JMAX, okJ))
nb = [[a ^ 1, a ^ 2, a ^ 4] for a in range(8)]
def act(v):        # K v and M v: RR+YY exchanges a full and an empty site (factor 2), -ZZ is diagonal
    Kv = [0]*256; Mv = [0]*256
    for c in range(256):
        x = v[c]
        for a in range(8):
            Mv[c ^ (1 << a)] += x
            for q in nb[a]:
                if a < q:
                    if (c >> a & 1) != (c >> q & 1): Kv[c ^ (1 << a) ^ (1 << q)] += 2*x; Kv[c] += x
                    else: Kv[c] -= x
    return Kv, Mv
v = [1]*256
for it in range(60):
    Kv, Mv = act(v); v = [20*x+a+3*b for x, a, b in zip(v, Kv, Mv)]; g = max(v)//10**6+1; v = [x//g for x in v]
Kv, Mv = act(v); nn = sum(x*x for x in v)
r = {sum(v[c]*v[c ^ (1 << a)] for c in range(256)) for a in range(8)}; z = {sum((2*(c >> a & 1)-1)*v[c]**2 for c in range(256)) for a in range(8)}
assert len(r) == 1 and z == {0}                                                        # exact: all <R_x> are equal, all <Z_x> vanish
m = F(r.pop(), nn); S0 = (F(sum(a*b for a, b in zip(v, Kv)), nn) + 12*m*m)/24; okS = S0 > SMIN
print('S0 = %.6f, above %s: %s' % (float(S0), SMIN, okS))
if ctl: print('RESULT CONTROLS REFUSED' if not okJ and not okS else 'RESULT BAD')
else: print('RESULT PASS' if okJ and okS else 'RESULT BAD')
