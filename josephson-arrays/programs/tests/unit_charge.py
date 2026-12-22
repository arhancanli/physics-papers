# Inequality (6.3), one step of the removal of a unit of charge, in imaginary time at T > 0: ring of 3 islands, random C, J, offsets.  usage: [control]
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from arrays import *
control = len(sys.argv) > 1; rng = np.random.default_rng(11); nv, cut = 3, 3; b = ring(nv); s = Full(nv, b, cut); gx, gw = np.polynomial.legendre.leggauss(12); t = Tally(); w = Tally()
for T in (.2, .6, 2., 6.):
    for case in range(4):
        J = .5+rng.random(nv); C = (1.+3*rng.random(nv)) if case % 2 else np.full(nv, 2.); q = .9*(rng.random(nv)-.5); beta = 1/T
        E, v, p = s.solve(J, C, q, T)
        if s.tail(v, p) > 3e-2: continue
        O = [v.T@s.S[x]@v for x in range(nv)]                     # exp(i theta_x) in the eigenbasis (raises n_x)
        Z = np.exp(-beta*(E-E[0])).sum(); X = [[(O[y]*O[x]) for y in range(nv)] for x in range(nv)]
        # G(x,0;y,t) = Tr e^{-(beta-t)H} O_y^* e^{-tH} O_x / Z, 0 <= t <= beta
        def G(x, y, tt): return np.exp(-(beta-tt)*(E-E[0]))@X[x][y].T@np.exp(-tt*(E-E[0]))/Z
        Jm = np.zeros((nv, nv))
        for k, (x, y) in enumerate(b): Jm[x, y] = Jm[y, x] = J[k]
        for x in range(nv):
            ep, em = C[x]*(1-2*q[x]), C[x]*(1+2*q[x])
            full = lambda u: np.exp(-ep*u)/(1-np.exp(-ep*beta))+np.exp(-em*(beta-u))/(1-np.exp(-em*beta))
            for y in range(nv):
                for tt in (0., .3*beta, .5*beta, .9*beta):
                    def rhs(k):
                        out = k(tt) if x == y else 0.
                        for lo, hi in ((0., tt), (tt, beta)):
                            if hi > lo:
                                for g_, w_ in zip(gx, gw):
                                    u = (lo+hi)/2+(hi-lo)/2*g_; out += (hi-lo)/2*w_*k(u)*sum(Jm[x, z]/2*G(z, y, (tt-u) % beta) for z in range(nv) if Jm[x, z])
                        return out
                    g = G(x, y, tt); f = rhs(full); t.add('(6.3): one unit of charge taken out', g, f, 1e-6)
                    w.add('(6.3) with half the right side', g, f/2)
if control:
    w.show("wrong", False); ok = all(w.v.values()); print('REFUSED every wrong variant is violated' if ok else 'RESULT a wrong variant was not violated'); sys.exit(1 if ok else 0)
t.show("claim"); bad = sum(t.v.values()); print('RESULT no violation of a claim' if not bad else 'FAILED'); sys.exit(1 if bad else 0)
