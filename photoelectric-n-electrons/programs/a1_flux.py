# Lemma 5.1, inequalities (5.1) and (5.2): momentum flux of ONE photon through a fixed or moving plane, on discretised kernels (rho = 1).
# usage: a1_flux.py            the inequalities with their correction terms (must hold)
#        a1_flux.py control    the same without the correction terms (must fail)
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.check()
import numpy as np
from numpy.polynomial import polynomial as P
control = 'control' in sys.argv
c = np.array([0, 0, 0, 0, 0, 126, -420, 540, -315, 70.])      # step from 0 to 1 on [1,2], polynomial of degree 9
d1, d3 = P.polyder(c), P.polyder(c, 3); u = np.linspace(0, 1, 4001)
dth = lambda s: np.where((s > 1) & (s < 2), P.polyval(np.clip(s-1, 0, 1), d1), 0.)
x3 = np.abs(P.polyval(u, d3)).max(); x1 = (P.polyval(u, d1)*(1+u)**2).max()
s = np.linspace(0.9, 2.1, 601); ds = s[1]-s[0]; ft = lambda f, q: (np.exp(-1j*np.outer(q, s))*f(s)).sum(1)*ds
fixed = moving = 1e9
for perp in (0.0, 0.3, 1.0, 3.0, 10.0):
    for K, n in ((25, 401), (50, 601)):
        k = np.linspace(-K, K, n); dk = k[1]-k[0]; w = np.sqrt(k*k+perp*perp)+1e-12; ok = w > 1e-6
        q = np.arange(-(n-1), n)*dk; A = ft(dth, q); Z = ft(lambda r: dth(r)*r, q); ix = np.arange(n)[:, None]-np.arange(n)[None, :]+n-1
        kk = k[:, None]+k[None, :]; C = kk*kk/(2*(w[:, None]+w[None, :]))*A[ix]*dk/(2*np.pi)        # i[|k|,B]
        B = kk/2*Z[ix]*dk/(2*np.pi); D = np.diag(1/w); sc = np.sqrt(w)                                # B: minus the time derivative of B, divided by rho'
        low = lambda M: np.linalg.eigvalsh(((M+M.conj().T)/2)[np.ix_(ok, ok)])[0]; cz = (q**2*np.abs(Z)).sum()*dk/(2*np.pi)
        fixed = min(fixed, low(C) if control else low(sc[:, None]*(C+x3/4*D)*sc[None, :]))
        for rp in (0.02, 0.1, 0.3, 1.0):
            M = C-rp*B
            moving = min(moving, low(M) if control else low(sc[:, None]*(M+rp**2/4*x1*np.diag(w)+(x3/4+rp*cz/4)*D)*sc[None, :]))
print('sup|theta\'\'\'| = %.1f   sup theta\'(s) s^2 = %.3f' % (x3, x1))
print('smallest eigenvalue, fixed plane  %s: %.3e' % ('without correction' if control else 'with correction', fixed))
print('smallest eigenvalue, moving plane %s: %.3e' % ('without corrections' if control else 'with corrections', moving))
good = fixed > -1e-6 and moving > -1e-6
print('RESULT a1 %s   memory %.0f MB' % ('PASSED' if good else 'FAILED', guard.mem())); sys.exit(0 if good else 1)
