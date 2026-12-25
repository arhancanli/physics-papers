# Lemma 4.2: the constant (J_0-4 pi/3)/r0^2, and a check of K0 against a direct sum of retarded dipole fields in space (complex frequency, so that all sums converge).
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from a_slab import *
ok = True
for r0 in (0.1, 0.05):
    L = Lat(r0); t = (L.J(0., 0., 0.)-4*PI/3)/r0**2; S = Lat(r0, 40.); d = abs(S.K0(.1, .05)-L.K0(.1, .05)); ok &= 0 <= t <= 4.9 and d < 1e-6
    print('r0 %.2f  K0(0,0) %.6f  theta %.4f (proved: between 0 and 4.9)   cut-off 60 -> 40 changes K0(0.1,0.05) by %.1e' % (r0, L.K0(0., 0.), t, d))
r0 = 0.05; L = Lat(r0); k, q, eps = 0.1, 0.05, 0.06; K = k+1j*eps; N = 500; n = np.arange(-N, N+1.); S = 0j
for i in range(0, len(n), 25):
    X, Y = np.meshgrid(n[i:i+25], n, indexing='ij'); R = np.hypot(X, Y); R[R == 0] = 1e9; y = Y/R
    S += np.sum(np.exp(1j*K*R+1j*q*X)*(K*K*(1-y*y)/R+(3*y*y-1)*(1/R**3-1j*K/R**2)))
P2 = (L.gx+q)**2+L.gy**2; K0c = L.st+np.sum(L.wt*(2*PI*gh(np.sqrt(P2), r0)**2*(K*K-L.gy**2)/np.sqrt(P2-K*K)+L.S0))
u = (np.arange(60000)+.5)*(np.log(60/r0)+12)/60000-12; Q = np.exp(u); rt = np.sqrt(Q*Q-K*K+0j); rt = np.where(rt.real < 0, -rt, rt)
own = 0.5*np.sum((Q*(2*K*K-Q*Q)/rt+Q*Q)*gh(Q, r0)**2*Q)*(u[1]-u[0]); G0 = 2j*PI*K*K/np.sqrt(K*K-q*q)*gh(q, r0)**2
a, b = S+(L.st-4.516811), G0+K0c-own; ok &= abs(a-b) < 1e-4
print('K = 0.1+0.06i, q = 0.05: sum in space %.5f%+.5fi   sum over G %.5f%+.5fi' % (a.real, a.imag, b.real, b.imag)); print('RESULT %s, mem %.0f MB' % ('ok' if ok else 'BAD', mem()))
