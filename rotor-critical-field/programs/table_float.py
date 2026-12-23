# The same numbers a second time: plain floating point, full momentum sums, another grid for (q, t0). No code shared with table_ball.py.
import numpy as np
from math import pi, sqrt
from scipy.special import erf
I = {2: 0.642882, 3: 0.455341}
def eps(L, d):
    e = 2-2*np.cos(2*pi*np.arange(L)/L); g = e
    for _ in range(d-1): g = np.add.outer(g, e).ravel()
    return np.sort(g)
for d, u, g in ((3, .1, 1e-4), (3, 1., 1e-4), (3, 4., 1e-4), (3, 1., 1.), (2, 1., 1e-4), (2, 1., 1.)):
    r = u/2; row = []
    for L in (4, 8, 16, 64):
        e = eps(L, d); nz = e[1:]; V = L**d; best = 0
        for t0 in np.geomspace(.03, 40, 90)*L*L:
            al = (erf(np.sqrt(t0*nz))/np.sqrt(nz)).sum()/V+2*sqrt(t0/pi)/V; be = np.exp(-t0*e).sum()/sqrt(pi*t0); nu = sqrt(r)*al
            for q in np.linspace(nu, .999, 60) if nu < 1 else ():
                a = (1-q)*((1+q)/2-nu)
                if a > 0: best = max(best, (1/(1/(2*a)+g/(2*pi*pi))-sqrt(r)*(1-q)*be/L**(d-2))/(2*pi))
        row.append(round(best, 6))
    n = 1-I[d]*sqrt(r); print('ROW d', d, 'U/J', u, 'g2J', g, row, 'limit', round(1/(1/pi+2*pi/(g*n*n))/g, 6), 'nbar', round(n, 5), flush=True)
print('RESULT table_float done')
