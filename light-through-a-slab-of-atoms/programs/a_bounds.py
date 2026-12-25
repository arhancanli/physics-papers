# Theorem 3.1 (3.4), (3.5) against the exact solution, random parameters; Lemma 4.3 against raw values. Floating point.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a_slab import *
rng = np.random.default_rng(1); viol = n = skip = 0; mt, mr, ml, mu = [], [], [], []
for r0 in (0.1, 0.05):
    L = Lat(r0); J0 = L.J(0., 0., 0.)
    for i in range(200):
        k = 10**rng.uniform(-2.7, -1); q = k*rng.uniform(0, .97); n2 = rng.uniform(1.03, 9.5); M = int(rng.integers(1, 60)) if i % 5 else int(rng.integers(100, 260)); ainv = 4*PI/(n2-1)+4*PI/3
        T, R, p, I = solve(L, ainv, k, q, M); kap = I['kap']; Q = bloch(ainv, k, q, I); beta = ainv-I['K0']; r, sg, eta, den = coef(Q, kap, beta, k)
        if beta < 0.7 or den <= 0: skip += 1; continue
        E = np.exp(2j*Q*M); eT = abs(T*np.exp(1j*kap*M)-fabry(r, Q*M))/(4*sg*eta*(1+r)/den); eR = abs(R+r*(1-E)/(1-r*r*E))/(2*sg*eta*(3+r)/den); n += 1; mt.append(eT); mr.append(eR); viol += (eT > 1)+(eR > 1)
        q = k*rng.uniform(0, 1); QQ = rng.choice([0., rng.uniform(0, 1.5)]); x = L.J(k, q, QQ)-J0; up = (C1*k*k+C3*q*q)/r0+VDD*QQ**2; lo = (C2*k*k+C3*q*q)/r0+VDD*QQ**2; ml.append(x/up); mu.append(-x/lo); viol += (x > up)+(x < -lo)
    del L
print('cases %d, outside the hypotheses %d, violations %d' % (n, skip, viol)); print('largest error/bound: transmission %.3f (median %.3f), reflection %.3f' % (max(mt), np.median(mt), max(mr)))
print('Lemma 4.3: J-J_0 divided by the bound: largest %.3f, smallest %.3f' % (max(ml), -max(mu))); print('RESULT %s, mem %.0f MB' % ('ok' if viol == 0 and n > 300 else 'BAD', mem()))
