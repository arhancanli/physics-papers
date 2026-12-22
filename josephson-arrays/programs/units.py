# Conversion of the numerical values in Table 2 and Section 1.6 to r = E_C/E_J.
from math import log
from scipy.special import ive
lower = {2: 2.41, 3: 4.82}
for d, x, e in ((2, 8.613e-6, .02), (3, 4.970e-6, .01)):       # critical J/U at g = 10^4 particles per site; E_J = 2 g J, E_C = U/2
    r = 1/(4e4*x); print('series, d=%d: r = %.2f (%.2f to %.2f), proved bound / value = %.1f per cent' % (d, r, r*(1-e), r*(1+e), 100*lower[d]/r))
U, dt = 4.25, .1; k = 1/(U*dt); q = ive(1, k)/ive(0, k); Ue = -2/dt*log(q)
print('time links exp(k cos), k = %.3f: I1/I0 = %.4f, effective U/J = %.2f, r = %.2f' % (k, q, Ue, Ue/2)); print('RESULT conversions done')
