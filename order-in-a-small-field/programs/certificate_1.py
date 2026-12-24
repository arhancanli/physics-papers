# Certificate 1.  (1) J = integral over [0,pi]^3 (dp/pi^3) of C_+ sqrt((1+C)/(1-C)), C = mean of cos p_j, is below 0.355:
#   upper sum; the integrand increases with C, so in each cell take the corner nearest to 0. Cell at the origin: integrand <= sqrt2/sqrt(1-C),
#   1-C >= 2|p|^2/(3 pi^2), the cell lies in an octant of a ball of radius sqrt3 h: contribution <= sqrt3*3h^2/(4 pi).
#   Floating point; the margin (about 1e-3) is far above all rounding errors.
# (2) S0 > 1.1: exact integers. Trial vector on the cube with 2x2x2 sites, symmetrised exactly; S0 = (bond sum + 12 m^2)/24.
import sys, math, itertools
import numpy as np
from fractions import Fraction as F
ctl = len(sys.argv) > 1 and sys.argv[1] == 'control'
JMAX, SMIN = (0.349, F(1101, 1000)) if ctl else (0.355, F(11, 10))      # the control asks for bounds that are false (J) or not reached (S0)
N = 400; h = math.pi/N; c = np.cos(np.arange(N)*h) + 1e-13
tot = 0.0
for i in range(N):
    C = (c[i] + c[:, None] + c[None, :])/3
    if i == 0: C[0, 0] = 0
    C = np.maximum(C, 0); tot += float((C*np.sqrt((1+C)/(1-C))).sum())
J = tot/N**3*(1+1e-9) + math.sqrt(3)*3*h*h/(4*math.pi)
okJ = J < JMAX
print('J <= %.6f, below %.3f: %s' % (J, JMAX, okJ))
n = 8; bonds = [(a, a ^ (1 << k)) for a in range(8) for k in range(3) if a < a ^ (1 << k)]
X = np.array([[0, 1], [1, 0]]); W = np.array([[0, 1], [-1, 0]]); Z = np.diag([-1, 1])
at = lambda o, x: np.kron(np.kron(np.eye(2**x, dtype=int), o), np.eye(2**(n-x-1), dtype=int))
R = [at(X, x) for x in range(n)]; Q = [at(W, x) for x in range(n)]; S = [at(Z, x) for x in range(n)]
K = sum(R[x]@R[y] - Q[x]@Q[y] - S[x]@S[y] for x, y in bonds); M = sum(R)      # K = sum of RR+YY-ZZ over the 12 bonds
e, U = np.linalg.eigh(-(K + 2.81*M).astype(float)); p = np.rint(np.abs(U[:, 0])*10**5).astype(np.int64)
sym = []                                                                      # the 48 symmetries of the cube, as maps of the 8 corners
for per in itertools.permutations(range(3)):
    for f in range(8): sym.append([sum(((a >> per[k] & 1) << k) for k in range(3)) ^ f for a in range(8)])
bit = lambda s, a: s >> (n-1-a) & 1
v = np.zeros(256, dtype=np.int64)
for g in sym:
    for s in range(256):
        t = sum(bit(s, a) << (n-1-g[a]) for a in range(8)); v[t] += p[s]; v[255 ^ t] += p[s]
nn = int(v@v); r = {int(v@(A@v)) for A in R}; z = {int(v@(A@v)) for A in S}
assert len(r) == 1 and z == {0}                                               # exact: all <R_x> are equal, all <Z_x> vanish
m = F(r.pop(), nn); S0 = (F(int(v@(K@v)), nn) + 12*m*m)/24; okS = S0 > SMIN
print('S0 = %.6f, above %s: %s' % (float(S0), SMIN, okS))
if ctl: print('RESULT CONTROLS REFUSED' if not okJ and not okS else 'RESULT BAD')
else: print('RESULT PASS' if okJ and okS else 'RESULT BAD')
