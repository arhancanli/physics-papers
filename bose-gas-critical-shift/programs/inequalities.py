# Numerical tests (floating point, exact integration on small rings) of the inequalities used in the proof, two components (N = 2):
#   part 1: ring of four sites with random couplings and site masses, ALL choices of the four points a,b,c,d, random cut-offs lam:
#           Lemma 8.2(iii), the bounds (S1) and (S2) of Proposition 8.3, equation of motion; four false versions must be violated.
#   part 2: ring of six sites, transfer matrix: Lemma 6.1 (1/G^ - E >= 1/chi and monotone), Lemma 7.1 (G falls with the distance); a false version must be violated.
import numpy as np, resource, itertools
rng = np.random.default_rng(20261231); N = 2; es = lambda s, *a: np.einsum(s, *a, optimize=True)
gx, gw = np.polynomial.legendre.leggauss(14); na = 20; th = 2*np.pi*np.arange(na)/na
types = [(i, j) for i in range(3) for j in range(3)]; tid = {t: k for k, t in enumerate(types)}
def site(k, u, slope):                                       # quadrature points in the plane for the weight exp(-k s/2 - u s^2/24)
    R = np.linspace(0, 30, 30001); v = k*R*R/2+u*R**4/24-slope*R; v -= v.min(); rm = R[np.where(v < 27)[0].max()]
    rad = rm*(gx+1)/2; w = rm*gw/2*rad*np.exp(-(k*rad**2/2+u*rad**4/24))
    return np.outer(rad, np.cos(th)).ravel(), np.outer(rad, np.sin(th)).ravel(), np.outer(w, np.ones(na)).ravel()
def moments(J, r, u):                                        # all moments of order <= 4 of phi^1, phi^2 on the ring with couplings J
    S = [site(J[i-1]+J[i]+r[i], u, (J[i-1]+J[i])*2.2) for i in range(4)]
    T = [np.exp(J[i]*(np.outer(S[i][0], S[(i+1) % 4][0])+np.outer(S[i][1], S[(i+1) % 4][1]))) for i in range(4)]
    ins = lambda i, t: S[i][0]**t[0]*S[i][1]**t[1]*S[i][2]
    n = 14*na; A = np.empty((81, n, n)); B = np.empty((81, n, n))
    for s, t in itertools.product(range(9), range(9)):
        A[9*s+t] = (ins(0, types[s])[:, None]*T[0])@(ins(1, types[t])[:, None]*T[1])
        B[9*s+t] = ((ins(2, types[s])[:, None]*T[2])@(ins(3, types[t])[:, None]*T[3])).T
    M = A.reshape(81, -1)@B.reshape(81, -1).T
    def mom(xs, ys):
        e = [[xs.count(i), ys.count(i)] for i in range(4)]; k = [tid[tuple(x)] for x in e]
        return M[9*k[0]+k[1], 9*k[2]+k[3]]/M[0, 0]
    I = range(4)
    return np.array([[mom((a, b), ()) for b in I] for a in I]), np.array([[[[mom((a, b), (c, d)) for d in I] for c in I] for b in I] for a in I])
low = {}; bad = dict.fromkeys(['coefficient u/3 of the first order lowered by 20 per cent', 'third order with the wrong sign', 'term with 1+N/2 dropped', 'middle term dropped'], 0)
def rec(k, v): low[k] = min(low.get(k, 9e9), float(v))
used = 0; eom = fd = 0.
for case in range(50):
    u = 10**rng.uniform(-1, 1); J = rng.uniform(.2, 1.3, 4); r = rng.uniform(-.3, 1., 4)*(1 if u > .5 else .5)+(.35 if u < 1 else -.3)
    if case % 5 == 0: J[3] = 0
    G, P = moments(J, r, u); K = np.diag(r)
    for i in range(4):
        j = (i+1) % 4; K[i, i] += J[i]; K[j, j] += J[i]; K[i, j] -= J[i]; K[j, i] -= J[i]
    err = abs(K@G+(u/6)*(N+2)*es('yyyx->yx', P)-np.eye(4)).max()      # equation of motion = test of the quadrature
    if err > 1e-4: continue
    used += 1; eom = max(eom, err); G2 = G*G; GG = es('ab,cd->abcd', G, G); first = (u/3)*es('ay,by,cy,dy->abcd', G, G, G, G)
    rec('(S1) upper bound: min (GG-P)/GG', ((GG-P)/GG).min()); rec('(S1) lower bound: min slack / first order', ((P-GG+first)/first).min())
    bad['coefficient u/3 of the first order lowered by 20 per cent'] += ((P-GG+.8*first)/first).min() < -1e-6
    for m in range(6):
        lam = np.ones(4) if m == 0 else rng.uniform(0, 1, 4) if m < 4 else np.eye(4)[rng.integers(4)]
        B = (u/3)*es('y,ay,by,cy,dy->abcd', lam, G, G, G, G); c = (u/3)**2
        T1 = c*es('y,cy,dy,az,bz,yz->abcd', lam, G, G, G, G, G2); T3 = c*(1+N/2)*es('y,ay,by,cz,dz,yz->abcd', lam, G, G, G, G, G2)
        T2 = c*(es('y,z,ay,yz,zb,cy,yz,zd->abcd', lam, lam, G, G, G, G, G, G)+es('y,z,az,yz,yb,cy,yz,zd->abcd', lam, lam, G, G, G, G, G, G))
        T = T1+T2+T3; rec('(S2): min slack / third order', ((GG-B+T-P)/T).min())
        for k, f in (('third order with the wrong sign', GG-B-T), ('term with 1+N/2 dropped', GG-B+T1+T2), ('middle term dropped', GG-B+T1+T3)): bad[k] += ((f-P)/T).min() < -1e-6
    if case < 12:                                            # Lemma 8.2(iii) against a difference quotient
        y = case % 4; h = np.eye(4)[y]*1e-4; d = -(moments(J, r+h, u)[0]-moments(J, r-h, u)[0])/2e-4
        fd = max(fd, abs(d-P[:, y, y, :]+(N/2)*(G*G[y, y]-P[:, :, y, y])).max()/abs(d).max()); rec('monotone in the mass: min of -dG/dh', d.min())
print('part 1: rings used', used, 'of 50; largest error in the equation of motion %.1e; Lemma 8.2(iii) relative error %.1e' % (eom, fd))
low2 = {}; bad2 = 0; n2 = 0; L = 6
for case in range(40):
    u = 10**rng.uniform(-1, 1.3); r = rng.uniform(-1, .5)*u**.5/2; X, Y, W = site(r, u, 0.)
    if abs(X).max() > 7: continue
    T = np.sqrt(W)[:, None]*np.exp(-((X[:, None]-X)**2+(Y[:, None]-Y)**2)/2)*np.sqrt(W)
    l, V = np.linalg.eigh(T); l = l/l.max(); keep = l > 1e-10; l = l[keep]; V = V[:, keep]; Q = (V.T@(X[:, None]*V))**2
    g = np.array([((l**(L-m))@Q@(l**m) if m else (l**L)@((V*X[:, None])**2).sum(0))/(l**L).sum() for m in range(L)])
    F = [sum(g[m]*np.cos(2*np.pi*p*m/L) for m in range(L)) for p in range(4)]; chi = F[0]; S = [1/F[p]-2+2*np.cos(2*np.pi*p/L) for p in range(4)]; n2 += 1
    for k, v in (('min (1/G^-E) chi - 1', min(S[1:])*chi-1), ('min step of (1/G^-E) chi', min(np.diff(S))*chi), ('min step of G, relative', min(-np.diff(g[:4]))/g[0])): low2[k] = min(low2.get(k, 9e9), v)
    bad2 += min(S[1:])*chi < 1.05
ok = used >= 40 and n2 >= 25 and eom < 1e-4 and fd < 1e-5 and min(low.values()) > 0 and min(low2.values()) > 0 and min(bad.values()) > 0 and bad2 > 0
for k, v in low.items(): print('  %-48s %.3e' % (k, v))
for k, v in bad.items(): print('  false version violated %4d times: %s' % (v, k))
print('part 2: rings of six sites', n2)
for k, v in low2.items(): print('  %-48s %.3e' % (k, v))
print('  false version violated %4d times: 1/G^ - E >= 1.05/chi' % bad2)
print('peak MB', round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)); print('RESULT ok' if ok else 'RESULT FAILED')
