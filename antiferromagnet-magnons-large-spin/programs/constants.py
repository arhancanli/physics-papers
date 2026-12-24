"""Plain arithmetic of the numerical constants in the paper (floating point, all inequalities have a visible margin)."""
from math import *
import numpy as np
bad = 0
def chk(name, value, bound):
    global bad
    ok = value <= bound; bad += not ok
    print('%-62s %14.6g <= %-10.6g %s' % (name, value, bound, 'ok' if ok else 'VIOLATED'))
G0 = 0.2527310099; S = 500.
# Section 5: moments of X = S^a_0 - M^a/V
sA2 = G0/.29; sB2 = max(2*(cosh(c)-1)/c**2 for c in np.linspace(.001, .21, 200))*.145*(6+7/S)
chk('s_A^2/S', sA2, .8716); chk('s_B^2/S (S = 500)', sB2, .8760)
sA, sB = sqrt(.8716), sqrt(.8760)
chk('(s_A+s_B)^2/2', (sA+sB)**2/2, 1.75); chk('largest Hoelder exponent', max((sA+sB)/sA, (sA+sB)/sB), 2.01)
def mom(j, a): return factorial(2*j)*1.8**j*(exp(a)-1)/a**j          # bound of <X^(2j)>/S^j ; needs a <= 0.018 S
X4, X6, X8 = mom(2, 1.6), mom(3, 2.8), mom(4, 3.9)
chk('<X^4>/S^2', X4, 120.1); chk('<X^6>/S^3', X6, 2955); chk('<X^8>/S^4', X8, 88600)
tail = lambda j: (2*S)**j*exp(-.032*S)
chk('m^2/S^2 : 1 - this', 9.8/S, .01961); chk('tail j=2', tail(2), .12)
chk('<n^2>', 4*X4+tail(2), 481); chk('<n^3>', 8*X6+tail(3), 23760); chk('<n^4>', 16*X8+tail(4), 1.54e6)
# Section 6: Theorem A
chk('9 <n^2>', 9*481, 4329); chk('S < 500: S(3+ln(2S+1))', 499.5*(3+log(1000)), 4950)
nu = sqrt(6*G0)/2-.5+G0; chk('nu', nu, .369); nu = .369; q = nu/(1+nu)
h = lambda p: -p*log(p)-(1-p)*log(1-p)
env = [s*(h(q**(2*s+1))+q**(2*s+1)*h(q)/(1-q)) for s in np.arange(.5, 40, .5)]
chk('S x entropy of the environment, S = 1/2 .. 39.5', max(env), .2); chk('6(nu+2nu^2)+0.2', 6*(nu+2*nu*nu)+.2, 5)
# Section 7: entropy bound
E = 23760/2.; I = sqrt(6*G0)/6
chk('S^2 <D^2>', E, 12000); chk('S x average of d_k at S = 500', .5*(.5+I)+2*sqrt(3.6*12000)+12000/S, 450)
# Section 8: heating
c = sqrt(24)/pi; th = 1/c**3; chk('theta/t^2', th, .27); th = .27
M1, M2, M3, M4 = sqrt(481), 481., 23760., 1.54e6
quad = 36*(M1+.5)*th+18*th*th; chk('coefficient of T^2/S^2', quad, 220)
xi = lambda m: sqrt(factorial(m))*th**(m/2); a = [1., sqrt(M1), sqrt(M2), sqrt(M3), sqrt(M4)]
P = [sum(comb(j, i)*xi(j-i)*a[i] for i in range(j+1))**2 for j in range(5)]     # <a*^j a^j> after heating
m1, m2, m3, m4 = P[1], P[2]+P[1], P[3]+3*P[2]+P[1], P[4]+6*P[3]+7*P[2]+P[1]
print('moments after heating: %.1f %.1f %.0f %.4g' % (m1, m2, m3, m4))
chk('<n^2>, heated', m2, 780); chk('<n^3>, heated', m3, 41000); chk('<n^4>, heated', m4, 2.9e6)
r1 = 3*sqrt(1.54e6*481); r2 = 3*sqrt(2.9e6*780); r3 = 3*41000.; r4 = 2.9e6*(1.1+5*log(2*S))/16/S**2
print('contributions to the coefficient of 1/S: %.0f %.0f %.0f %.1f' % (r1, r2, r3, r4)); chk('coefficient of 1/S', r1+r2+r3+r4, 4e5)
s = np.linspace(0, 6, 301); y, z = np.meshgrid(s, s)      # y = n_x/2S, z = n_y/2S
lhs = np.abs(np.sqrt(np.maximum(1-y, 0)*np.maximum(1-z, 0))-1+(y+z)/2); chk('sup of |r_x r_y-1+(y+z)/2|/((y+z)^2/2)', (lhs[1:, 1:]/((y+z)**2/2)[1:, 1:]).max(), 1)
print('RESULT ok' if not bad else 'RESULT FAIL')
