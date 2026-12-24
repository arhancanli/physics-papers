# Tests with dense matrices, 2 to 8 sites, floating point. No part of the proof. Numbers of statements as in the paper.
# H = -1/2 sum (RR+YY-D ZZ) - mu/2 sum Z - lam sum R.   'control': false variants, each must be refuted.
import sys, itertools
import numpy as np
np.seterr(all='ignore')      # some numerical libraries raise spurious warnings in matrix products
ctl = len(sys.argv) > 1 and sys.argv[1] == 'control'
rng = np.random.default_rng(11); TOL = -1e-9; bad = 0
X = np.array([[0, 1], [1, 0]], float); W = np.array([[0, 1], [-1, 0]], float); Z = np.diag([-1., 1.])      # W real, Y = -iW or iW, YY' = -WW'
at = lambda o, x, n: np.kron(np.kron(np.eye(2**x), o), np.eye(2**(n-x-1)))
ops = {n: [[at(o, x, n) for x in range(n)] for o in (X, W, Z)] for n in range(2, 9)}
ring = lambda n: [(i, (i+1) % n) for i in range(n)]
cube = [(a, a ^ (1 << k)) for a in range(8) for k in range(3) if a < a ^ (1 << k)]
def ham(n, b, D, mu, lam, w=1.):
    R, Q, S = ops[n]; H = np.zeros((2**n, 2**n)); D = np.broadcast_to(D, len(b)); mu = np.broadcast_to(mu, n); lam = np.broadcast_to(lam, n)
    for (x, y), d in zip(b, D): H += w*(-.5*(R[x]@R[y]-Q[x]@Q[y])+.5*d*S[x]@S[y])
    for x in range(n): H -= .5*mu[x]*S[x]+lam[x]*R[x]
    return H
def low(H): e, U = np.linalg.eigh(H); return e[0], U[:, 0]
def report(name, margin, control=False):
    global bad
    good = margin < -1e-4 if control else margin >= TOL
    bad += not good; print('%-78s %.2e  %s' % (name, margin, 'refuted' if control and good else 'ok' if good else 'BAD'))

def third_axis(n, b, D, mu, lam):                       # Lemma 4.1: <Y_xY_y> - norm of the connected matrix of (R,Z)
    R, Q, S = ops[n]; p = low(ham(n, b, D, mu, lam))[1]; r = [A@p for A in R]; s = [A@p for A in S]; q = [A@p for A in Q]; w = 9.
    for x in range(n):
        for y in range(x):
            K = [[u[x]@v[y]-(p@u[x])*(p@v[y]) for v in (r, s)] for u in (r, s)]; w = min(w, q[x]@q[y]-np.linalg.norm(K, 2))
    return w
def mirror(n, b, D, comp, start):                       # Lemma 5.1(a): min over h of E(h), by h -> mean values (E does not increase)
    A = ops[n][0] if comp == 'R' else ops[n][2]; c, sg = (1., -1.) if comp == 'R' else (D, 1.); H = ham(n, b, D, 0, 0); E0 = low(H)[0]; h = start
    for it in range(25):
        e, p = low(H-.5*c*sum(h[i]*(A[x]+sg*A[y]) for i, (x, y) in enumerate(b))); val = e+.25*c*(h**2).sum(); u = [p@(M@p) for M in A]
        h = np.array([u[x]+sg*u[y] for x, y in b])
    return val-E0
def commutator(n, b, D):                                # formula (5.5) for the double commutator
    R, Q, S = ops[n]; H = ham(n, b, D, 0, 0); p = low(H)[1]; f = rng.normal(size=n); A = sum(f[x]*R[x] for x in range(n)); C = H@A-A@H
    v = p@((A@C-C@A)@p); a = [-(p@(Q[x]@(Q[y]@p))) for x, y in b]; c = [-(p@(S[x]@(S[y]@p))) for x, y in b]
    return -abs(v-sum(2*(f[x]**2+f[y]**2)*(a[i]+D*c[i])+4*f[x]*f[y]*(c[i]+D*a[i]) for i, (x, y) in enumerate(b)))
def modes(n, b, d, k, pos, mu, lam, w, fac=1.):         # Lemma 9.1, D = 1, in dimension d (E = 2d(1-C))
    R, Q, S = ops[n]; H1 = ham(n, b, 1., 0, 0, w); E1 = low(H1)[0]; p = low(ham(n, b, 1., mu, lam, w))[1]; exc = p@(H1@p)-E1
    a2 = -np.mean([p@(Q[x]@(Q[y]@p)) for x, y in b]); a3 = -np.mean([p@(S[x]@(S[y]@p)) for x, y in b]); tot = 0.
    G0 = np.array([[(R[x]@p)@(R[y]@p) for y in range(n)] for x in range(n)])
    for q in k:
        C = np.mean(np.cos(q))
        if 1e-9 < C < 1-1e-9:
            ph = np.exp(1j*pos@q); G = (ph.conj()@G0@ph).real/n; g = np.sqrt((a2+a3)*(1+C)/(1-C))*fac; tot += 2*d*(1-C)*max(G-g, 0)**2/G
    return 4*exc-tot
def elementary(n, b, d, D, mu, lam, w, con=1.):         # Section 9.1, finite volume: lam m >= e(0,0)-e(lam,0)-mu^2/(16 d D)
    e = lambda m, l: low(ham(n, b, D, m, l, w))[0]/n; p = low(ham(n, b, D, mu, lam, w))[1]; m = p@(sum(ops[n][0])@p)/n
    return min(lam*m-(e(0, 0)-e(0, lam)-con*mu*mu/(16*d*D)), e(mu, 0)-(e(0, 0)-con*mu*mu/(16*d*D)))
def ferro(t, th, lam):                                  # inequality (6.4) on the 2x2x2 torus with doubled bonds, D = -1+t
    p = low(ham(8, cube, -1+t, 6*th*t, lam, 2.))[1]; exc = p@(ham(8, cube, -1., 0, 0, 2.)@p)/8+1.5
    k = np.mean([p@(ops[8][2][x]@(ops[8][2][y]@p)) for x, y in cube]); z = p@(ops[8][2][0]@p); m = p@(ops[8][0][0]@p)
    return -(1.5*t*th*th+lam*np.sqrt(1-th*th))-(exc+1.5*t*k-3*t*th*z-lam*m)
graphs = {'pair': (2, [(0, 1)]), 'path': (3, [(0, 1), (1, 2)]), 'ring4': (4, ring(4)), 'ring5': (5, ring(5)), 'ring6': (6, ring(6)), 'K4': (4, list(itertools.combinations(range(4), 2)))}
rk = lambda n: ([np.array([2*np.pi*j/n]) for j in range(n)], np.arange(n).reshape(-1, 1)); ck = [np.pi*np.array(q) for q in itertools.product((0, 1), repeat=3)]; cp = np.array([[a >> k & 1 for k in range(3)] for a in range(8)])
if ctl:
    report('Lemma 4.1 with D = -1.5 (outside its range)', min(third_axis(6, ring(6), -1.5, m, .05) for m in (0, .5, 1.5)), True)
    report('Lemma 5.1(a) with D = -0.5 (outside its range)', min(mirror(6, ring(6), -.5, 'R', rng.normal(size=6)*2) for _ in range(12)), True)
    report('Lemma 9.1 with half of G_0', min(modes(6, ring(6), 1, *rk(6), m, l, 1., .5) for m in (0, 1, 2) for l in (.01, .1)), True)
    report('Section 9.1 with a tenth of the constant', min(elementary(6, ring(6), 1, 1., m, l, 1., .1) for m in (.5, 1, 2) for l in (.01, .1)), True)
    print('RESULT CONTROLS REFUTED' if not bad else 'RESULT BAD'); sys.exit()
report('Lemma 4.1, 6 graphs, uniform field and source, 480 cases', min(third_axis(n, b, D, m, l) for n, b in graphs.values() for D in (-1, -.9, 0, .5, 1.) for m in (0, .3, 1, 3.5) for l in (.01, .1, .3, 1.)))
w = 9.
for _ in range(150):
    n = int(rng.integers(3, 7)); b = [e for e in itertools.combinations(range(n), 2) if rng.random() < .6] or [(0, 1)]
    w = min(w, third_axis(n, b, rng.uniform(-1, 1, len(b)), rng.uniform(-3, 3, n), 10**rng.uniform(-2, 0, n)))
report('Lemma 4.1, 150 random graphs, couplings, fields and sources', w)
report('Lemma 5.1(a), rings with 4 and 6 sites, R and Z, D = 0 to 1, 60 starts', min(mirror(n, ring(n), D, c, rng.normal(size=n)*rng.choice([.3, 1, 3])) for n in (4, 6) for D, c in ((0, 'R'), (.5, 'R'), (1., 'R'), (.5, 'Z'), (1., 'Z')) for _ in range(6)))
w = 9.
for _ in range(200):                                    # Lemma 5.1(b) for random pure states near and far from the minimum
    R, Q, S = ops[6]; H = ham(6, ring(6), -1., 0, 0); v = rng.normal(size=64)*rng.choice([0, .1, 1])+low(H-.3*sum(R)*rng.random()-.2*sum(S)*rng.normal())[1]; v /= np.linalg.norm(v)
    g = rng.normal(size=2); g /= np.linalg.norm(g); u = [v@((g[0]*R[x]+g[1]*S[x])@v) for x in range(6)]; w = min(w, 8*(v@(H@v)+3)-sum((u[x]-u[y])**2 for x, y in ring(6)))
report('Lemma 5.1(b), 200 states on the ring with 6 sites', w)
report('formula (5.5) for the double commutator, 20 cases', min(commutator(n, b, D) for n, b in ((4, ring(4)), (6, ring(6)), (8, cube)) for D in (0, .4, 1.) for _ in range(2)))
report('Lemma 9.1, rings with 4, 6, 8 sites and the 2x2x2 torus', min([modes(n, ring(n), 1, *rk(n), m, l, 1.) for n in (4, 6, 8) for m in (0, .5, 1, 2, 4) for l in (.01, .1, 1)]+[modes(8, cube, 3, ck, cp, m, l, 2.) for m in (0, 2, 6) for l in (.01, .1, 1)]))
report('Section 9.1, elementary bound, rings and the 2x2x2 torus', min([elementary(n, ring(n), 1, D, m, l, 1.) for n in (4, 6) for D in (.2, .6, 1.) for m in (.1, .5, 1, 3) for l in (.01, .1, 1)]+[elementary(8, cube, 3, D, m, l, 2.) for D in (.5, 1.) for m in (.5, 3) for l in (.05, .5)]))
report('inequality (6.4) near D = -1, 2x2x2 torus', min(ferro(t, th, l) for t in (.1, .01) for th in (-.5, 0, .9) for l in (.13, 1.)))
print('RESULT PASS' if not bad else 'RESULT BAD')
