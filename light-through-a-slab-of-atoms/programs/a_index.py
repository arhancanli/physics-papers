# Bounds (3.9), (3.10), (3.11) (Lorentz-Lorenz index instead of the lattice index) against the exact solution of (2.9), random parameters. Floating point.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a_slab import *
rng = np.random.default_rng(5); ra, rt, rg, sk = [], [], [], 0
for r0 in (0.1, 0.07):
    L = Lat(r0)
    for i in range(150):
        k = 10**rng.uniform(-2.7, -1); q = k*rng.uniform(0, .95)*(i % 3 > 0); n2 = rng.uniform(1.03, 9); M = int(rng.integers(1, 300)); ainv = 4*PI/(n2-1)+4*PI/3
        T, R, p, I = solve(L, ainv, k, q, M); kap = I['kap']; Q = bloch(ainv, k, q, I); beta = ainv-I['K0']; r, sg, eta, den = coef(Q, kap, beta, k); B = index_bounds(k, r0, ainv, 0., q, Q, 1.)
        if B is None or beta < 0.7 or den <= 0: sk += 1; continue
        d2 = B[0]; ra.append(abs((Q*Q+q*q)/k**2-n2)/d2); Qn = np.sqrt(n2*k*k-q*q); rn = (Qn-kap)/(Qn+kap); rho = max(r, rn); dQ = k*k*d2/(Q+Qn)
        dr = 2*kap*dQ/((Q+kap)*(Qn+kap))+r*(Q+kap)**2/24
        rt.append(abs(T*np.exp(1j*kap*M)-fabry(rn, Qn*M))/(4*sg*eta*(1+r)/den+(1+rho**2)/(1-rho**2)*dQ*M+2*dr/(1-rho**2)))
        if i % 3 == 0:                           # one resonance at wr
            wr = k*rng.uniform(1.5, 8); bet = (wr*wr-k*k)/ainv; A = lambda x: (wr*wr-x*x)/bet; h = 1e-3*k
            Qf = lambda x: bloch(A(x), x, 0., dict(kap=x, K0=L.K0(x, 0.), vs=[L.v(x, 0., d) for d in range(1, 7)], g=1.)); nf = lambda x: np.sqrt(1+4*PI/(A(x)-4*PI/3))
            ng = (Qf(k+h)-Qf(k-h))/2/h; ngL = ((k+h)*nf(k+h)-(k-h)*nf(k-h))/2/h; b = index_bounds(k, r0, ainv, 2*k*k/bet, 0., Q, ng)
            if b: rg.append(abs(ng-ngL)/b[2])
    del L
v = sum(x > 1 for x in ra+rt+rg); print('cases %d (group index %d), outside the hypotheses %d, violations %d' % (len(ra), len(rg), sk, v))
print('largest true value/bound: (3.9) %.3f  (3.10) %.3f  (3.11) %.3f' % (max(ra), max(rt), max(rg))); print('RESULT %s, mem %.0f MB' % ('ok' if v == 0 and len(ra) > 200 else 'BAD', mem()))
