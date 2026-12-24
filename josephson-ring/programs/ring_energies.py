"""Exact ground state energies of small rings of hard-core bosons with one weak plane.  Floating point; a test, no part of a proof.
A ring has R layers; a layer is a cycle (lat = (L,)) or a torus (lat = (L, L)).  Between layer R and layer 1 sit the weak bonds
with strength lam and phase phi.  X = A/(R-1+1/lam), A = number of sites of a layer.
usage: ring_energies.py            tests, last line RESULT PASS
       ring_energies.py control    false variants that must be refuted, last line RESULT CONTROLS REFUTED"""
import itertools, resource, sys
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla

LAMS = [1., .3, .1, .01, .001]
PHIS = [np.pi/3, 2*np.pi/3, np.pi]
bad = 0
def check(ok, text):
    global bad
    if not ok: bad += 1; print('BAD', text)

class Ring:
    def __init__(s, R, lat, N, pot=None):
        pts = list(itertools.product(range(R), *[range(l) for l in lat])); no = {p: i for i, p in enumerate(pts)}
        s.R, s.N, s.n = R, N, len(pts); s.A = s.n//R; s.layer = np.array([p[0] for p in pts])
        s.st = np.sort(np.array([sum(1 << i for i in c) for c in itertools.combinations(range(s.n), N)], dtype=np.int64))
        strong, s.weak = [], []
        for p in pts:
            for a, l in enumerate(lat, 1):
                q = list(p); q[a] = (p[a]+1) % l; strong.append((no[p], no[tuple(q)]))
            if p[0] < R-1: strong.append((no[p], no[(p[0]+1,)+p[1:]]))
            else: s.weak.append((no[p], no[(0,)+p[1:]]))
        m = s.hops(strong); s.H0 = -(m+m.T).tocsr(); s.W = s.hops(s.weak)
        if pot: s.H0 = s.H0+sp.diags(sum(pot*(-1)**sum(p)*((s.st >> no[p]) & 1) for p in pts).astype(float))
    def hops(s, bonds):                                  # sum of S+_y S-_z on the states with N particles
        I, J = [], []
        for y, z in bonds:
            j = np.nonzero(((s.st >> z) & 1 == 1) & ((s.st >> y) & 1 == 0))[0]
            J.append(j); I.append(np.searchsorted(s.st, s.st[j] ^ (1 << z) ^ (1 << y)))
        I, J = np.concatenate(I), np.concatenate(J); d = len(s.st)
        return sp.csr_matrix((np.ones(len(I)), (I, J)), shape=(d, d))
    def low(s, lam, phi):
        w = np.exp(1j*phi)*s.W; h = s.H0-lam*(w+w.conj().T)
        if abs(np.sin(phi)) < 1e-14: h = h.real
        if h.shape[0] <= 700: e, v = np.linalg.eigh(h.toarray()); return e[0], v[:, 0]
        e, v = sla.eigsh(h, k=2, which='SA', tol=1e-12, ncv=30); i = int(np.argmin(e)); return e[i], v[:, i]
    def gamma(s, v):                                     # layer matrix: mean of <S+_y S-_z> over y in layer j, z in layer k
        up = np.sort(np.array([sum(1 << i for i in c) for c in itertools.combinations(range(s.n), s.N-1)], dtype=np.int64))
        M = np.zeros((s.n, len(up)))
        for z in range(s.n):
            j = np.nonzero((s.st >> z) & 1)[0]; M[z, np.searchsorted(up, s.st[j] ^ (1 << z))] = v[j]
        c = M@M.T; P = np.array([(s.layer == k)/s.A for k in range(s.R)]); return P@c@P.T
    def X(s, lam): return s.A/(s.R-1+1/lam)

def tests():
    cases = [(4, (4,), 8), (4, (4,), 5), (4, (4,), 2), (3, (4,), 6), (3, (4,), 3), (5, (3,), 7), (5, (3,), 4), (3, (5,), 7), (3, (3, 3), 4), (3, (3, 3), 5)]
    print('ratio = D(phi)/((1-cos phi) X), smallest and largest value over phi = pi/3, 2pi/3, pi')
    print('%-24s %s   largest D/(phi^2 X/2)' % ('ring, particles', ' '.join('  lam=%-7g' % l for l in LAMS)))
    allr = []
    for R, lat, N in cases:
        r = Ring(R, lat, N); out = []; up = 0
        for lam in LAMS:
            e0 = r.low(lam, 0.)[0]; D = np.array([r.low(lam, p)[0]-e0 for p in PHIS]); X = r.X(lam)
            q = D/((1-np.cos(PHIS))*X); out.append('%.3f-%.3f' % (q.min(), q.max())); allr += list(q)
            u = (D/(np.array(PHIS)**2*X/2)).max(); up = max(up, u); check(u <= 1+1e-7, 'upper bound'); check(D.min() > 0, 'D > 0')
        if N < 6:
            a = r.low(.3, 1.)[0]; check(abs(a-r.low(.3, 1+2*np.pi)[0]) < 1e-9 and abs(a-r.low(.3, -1.)[0]) < 1e-9, 'period, evenness')
        print('R=%d layer=%-7s N=%d    %s   %.3f' % (R, 'x'.join(map(str, lat)), N, ' '.join('%-13s' % o for o in out), up)); sys.stdout.flush()
    print('all ratios between %.3f and %.3f' % (min(allr), max(allr)))
    print('order with FREE faces (lam = 0): Gamma(j,k)/(rho(1-rho))')
    for R, lat, N in cases:
        r = Ring(R, lat, N); v = np.abs(r.low(0., 0.)[1]); rho = N/r.n; G = r.gamma(v)/(rho*(1-rho))
        print('R=%d layer=%-7s N=%d    face with itself %.3f   opposite faces %.3f   smallest entry %.3f' % (R, 'x'.join(map(str, lat)), N, G[0, 0], G[0, -1], G.min())); sys.stdout.flush()
        check(G.min() > 0, 'Gamma > 0')
    for R, L, N, lam, phi in [(3, 3, 4, 1., 1.), (3, 3, 2, .1, 2.5), (4, 3, 5, .3, 2.), (4, 3, 6, .001, np.pi), (3, 4, 6, .05, 1.7)]:
        r = Ring(R, (L,), N); print('CROSS %d %d %d %.17g %.17g %.12f %.12f' % (R, L, N, lam, phi, r.low(lam, phi)[0], r.low(lam, 0.)[0]))

def controls():
    n = 0
    r = Ring(3, (4,), 6); D = r.low(.001, np.pi)[0]-r.low(.001, 0.)[0]
    q = max((r.low(l, p)[0]-r.low(l, 0.)[0])/(p*p*r.X(l)/4) for l in LAMS for p in PHIS)
    print('upper bound with X/2 in the place of X: largest quotient %.3f (must exceed 1)' % q); n += q > 1
    q1, q2 = D/(2*r.X(.001)), D/(2*r.A/r.R); print('lam = .001, phi = pi: ratio %.3f; with the scale A/R alone %.5f (must collapse)' % (q1, q2)); n += q2 < .01 < q1
    r = Ring(8, (2,), 5); D = r.low(1., np.pi)[0]-r.low(1., 0.)[0]; q1, q2 = D/(2*r.X(1.)), D/(2*r.A)
    print('ladder R = 8, lam = 1, phi = pi: ratio %.3f; with the scale lam*A alone %.4f (must be 8 times smaller)' % (q1, q2)); n += q2 < q1/7
    for pot in (0, 8.):
        r = Ring(4, (4,), 8, pot); D = r.low(1., np.pi)[0]-r.low(1., 0.)[0]; G = r.gamma(np.abs(r.low(0., 0.)[1])); q = D/(2*r.X(1.))
        print('staggered potential %g: ratio %.4f, opposite free faces Gamma = %.5f' % (pot, q, G[0, -1]))
    n += q < .02 and G[0, -1] < .002
    return n

if __name__ == '__main__':
    ctl = 'control' in sys.argv[1:]
    if ctl: ok = controls() == 4
    else: tests(); ok = bad == 0
    mb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)
    if mb > 600: ok = False; print('BAD memory')
    print('RESULT '+(('CONTROLS REFUTED' if ctl else 'PASS') if ok else 'FAIL')); sys.exit(not ok)
