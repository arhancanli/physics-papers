# Table 1 a second time, in floating point, by another route: the depths come from the numerical solution of London's difference equation on a slab of 4000 layers.
import math
import numpy as np
from scipy.linalg import solveh_banded
def depth(s, N=4000):
    # maximise a_N - a_1 - (s/2) sum a^2 - (1/2) sum (a_{i+1}-a_i)^2 ; half the optimal a_N - a_1 is the depth
    d = np.full(N, 2.0+s); d[0] = d[-1] = 1.0+s; e = np.full(N, -1.0); e[0] = 0; r = np.zeros(N); r[0], r[-1] = -1, 1
    a = solveh_banded(np.vstack([e, d]), r); return (a[-1]-a[0])/2
I = {2: 0.6428820, 3: 0.4553435}
for d, u, s in [(3, .01, .01), (3, .1, .01), (3, 1, .01), (3, 2, .01), (3, .1, 1), (2, .1, .01), (2, .5, .01)]:
    n = 1-2*I[d]*math.sqrt(u/2); lo, B, A = depth(s), depth(s*n), depth(s*n*n)
    c = lambda t: (A*t*t-lo)/(t-1); ts = np.linspace(1.0005, 3, 400001); hi = c(ts).min()/2; t2 = np.linspace(0, .9995, 400001); low = ((lo-A*t2*t2)/(1-t2)).max()/2   # slopes of supporting lines, by search
    H0 = 1/(1/math.pi+math.pi/(s*n*n/2)); print('ROW', d, u, s, '|', *('%.6f' % x for x in (n, lo, B, A, low, hi, H0)))
print('RESULT table_float done')
