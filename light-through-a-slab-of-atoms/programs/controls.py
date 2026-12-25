# False statements that the same tests must reject. If one of them passes, the tests are worthless.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a_slab import *
rng = np.random.default_rng(3); L = Lat(0.1); v = [0, 0, 0]; N = 60
for i in range(N):
    k = 10**rng.uniform(-2, -1); n2 = rng.uniform(1.5, 9); M = int(rng.integers(20, 200)); ainv = 4*PI/(n2-1)+4*PI/3; T, R, p, I = solve(L, ainv, k, 0., M); Q = bloch(ainv, k, 0., I)
    beta = ainv-I['K0']; r, sg, eta, den = coef(Q, k, beta, k); e = abs(T*np.exp(1j*k*M)-fabry(r, Q*M)); n = np.sqrt(n2); rn = (n-1)/(n+1)
    v[0] += e > 0.5*4*sg*eta*(1+r)/den                                   # (3.4) with half the bound
    v[1] += abs(T*np.exp(1j*k*M)-fabry(rn, n*k*M)) > 4*sg*eta*(1+r)/den  # (3.4) with the Lorentz-Lorenz index
    v[2] += abs(T*np.exp(1j*k*M)-fabry(r, Q*M)*np.exp(1j*k)) > 4*sg*eta*(1+r)/den   # thickness wrong by one layer of vacuum
J0 = L.J(0., 0., 0.); w = 0 <= (J0-4*PI/2.9)/0.01 <= 4.9                 # 4 pi/2.9 instead of 4 pi/3 in Lemma 4.2
names = ('half the bound (3.4)', 'Lorentz-Lorenz index in (3.4)', 'thickness wrong by one layer')
for a, b in zip(names, v): print('false statement "%s": violated in %d of %d cases: %s' % (a, b, N, 'REJECTED' if b else 'PASSED'))
print('false statement "4 pi/2.9 in Lemma 4.2": %s' % ('PASSED' if w else 'REJECTED')); print('RESULT %s, mem %.0f MB' % ('ok' if all(v) and not w else 'BAD', mem()))
