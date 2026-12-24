"""Tests of the single inequalities of the proof on small rings with one weak plane.  Numpy only; written separately from
ring_energies.py, which is used only as a file of numbers.  Floating point; no part of a proof.
usage: inequalities.py LOG         LOG = output of ring_energies.py; last line RESULT PASS
       inequalities.py control     false variants that must be refuted; last line RESULT CONTROLS REFUTED"""
import sys, resource
from itertools import combinations
import numpy as np
rng = np.random.default_rng(20261224)
bad = 0
def check(ok, text):
    global bad
    if not ok: bad += 1; print('BAD', text)

# ---- sectors with N particles, as dictionaries of sets of occupied sites (k, x), k = 1..R, x mod L
def sector(R, L, N): return [frozenset(c) for c in combinations([(k, x) for k in range(1, R+1) for x in range(L)], N)]
def energy(R, L, N, lam, phi):
    conf = sector(R, L, N); no = {c: i for i, c in enumerate(conf)}; H = np.zeros((len(conf),)*2, complex)
    for c in conf:
        for k, x in c:
            to = [((k, (x+1) % L), 1.), ((k, (x-1) % L), 1.)]
            to.append(((k+1, x), 1.) if k < R else ((1, x), lam*np.exp(-1j*phi)))       # S+_(1) S-_(R)
            to.append(((k-1, x), 1.) if k > 1 else ((R, x), lam*np.exp(1j*phi)))        # S+_(R) S-_(1)
            for s, a in to:
                if s not in c: H[no[c-{(k, x)} | {s}], no[c]] -= a
    assert abs(H-H.conj().T).max() < 1e-12
    e, v = np.linalg.eigh(H.real if abs(H.imag).max() < 1e-13 else H); return e, v[:, 0], conf, no

# ---- full space of a ring with n = R*L sites (all particle numbers), dense matrices
class Full:
    def __init__(s, R, L):
        s.R, s.L, s.n = R, L, R*L; low = np.array([[0., 1.], [0., 0.]])
        s.S = [np.kron(np.kron(np.eye(2**i), low), np.eye(2**(s.n-i-1))) for i in range(s.n)]; s.num = sum(np.diag(a.T@a) for a in s.S)
        i = lambda k, x: k*L+x % L
        s.b = [(i(k, x), i(k, x+1), 0) for k in range(R) for x in range(L if L > 2 else 1)]+[(i(k, x), i(k+1, x), 0) for k in range(R-1) for x in range(L)]
        s.b += [(i(R-1, x), i(0, x), 1) for x in range(L)]
        s.hop = [s.S[y].T@s.S[z] for y, z, w in s.b]
    def H(s, lam, phi):
        h = -sum(((lam*np.exp(1j*phi)) if w else 1.)*m for m, (y, z, w) in zip(s.hop, s.b)); h = h+h.conj().T
        return h.real if abs(np.sin(phi)) < 1e-14 else h
    def grounds(s, lam):
        h = s.H(lam, 0.); E, psi = [], []
        for N in range(s.n+1):
            j = np.nonzero(s.num == N)[0]; e, v = np.linalg.eigh(h[np.ix_(j, j)]); w = np.zeros(2**s.n); w[j] = np.abs(v[:, 0]); E.append(e[0]); psi.append(w)
        return h, np.array(E), psi
    def betas(s):
        out = [np.array([1./s.L**.5 if i//s.L == k else 0. for i in range(s.n)]) for k in range(s.R)]; return out+[np.full(s.n, s.n**-.5)]

def comparison(factor, verbose=True):
    """least value of  omega(H(phi)-mu N) - E_mu + excess(Phi) - factor * sum t_b |v_y u_z - e^{iA} v_z u_y|^2, omega found by a descent"""
    worst = 0.; starts = 0; viol = 0; exc_max = 0.
    for R, L in ((3, 3), (4, 2)):
        F = Full(R, L)
        for lam in (0., .05, .4, 1.):
            h, E, psi = F.grounds(lam)
            for N in (1, 3, F.n//2, F.n-2):
                mu = E[N]-E[N-1]; Emu = E[N]-mu*N
                for be in F.betas():
                    if be.max() > .4 and abs(be[0]) < 1e-12 and factor > 1: continue
                    f = sum(b*(a@psi[N]) for b, a in zip(be, F.S)); nb = f@f; Ph = (psi[N]+f/nb**.5)/2**.5
                    u = np.array([Ph@(a@Ph) for a in F.S]); exc = Ph@(h@Ph)-mu*(Ph@(F.num*Ph))-Emu; exc_max = max(exc_max, exc*nb/9)
                    check(exc <= 9/nb+1e-9, 'excess energy of the reference state'); check(u.min() > 0 and u.max() <= .5+1e-12, 'profile')
                    for phi in (0., np.pi):
                        Hp = F.H(lam, phi); t = [lam if w else 1. for *_, w in F.b]; ph = [np.exp(1j*phi) if w else 1. for *_, w in F.b]
                        for start in range(2):
                            starts += 1; v = rng.uniform(-.5, .5, F.n) if start else np.array([.5*(-1)**(i+i//F.L) for i in range(F.n)]); v = v.astype(complex); val = None
                            for it in range(14):          # the gradient term is convex in omega: linearise it and take the lowest state
                                d = [v[y]*u[z]-p*v[z]*u[y] for (y, z, w), p in zip(F.b, ph)]
                                c = np.zeros(F.n, complex)
                                for (y, z, w), p, tb, q in zip(F.b, ph, t, d): c[y] += tb*np.conj(q)*u[z]; c[z] -= tb*np.conj(q)*p*u[y]
                                M = Hp-np.diag(mu*F.num); G = sum(ci*a for ci, a in zip(c, F.S)); M = M-factor*(G+G.conj().T)
                                M = M.real if abs(M.imag).max() < 1e-13 else M; w0 = np.linalg.eigh(M)[1][:, 0]
                                v = np.array([np.vdot(w0, a@w0) for a in F.S])
                                g = sum(tb*abs(v[y]*u[z]-p*v[z]*u[y])**2 for (y, z, w), p, tb in zip(F.b, ph, t))
                                new = np.vdot(w0, Hp@w0).real-mu*np.vdot(w0, F.num*w0).real-Emu+exc-factor*g
                                if val is not None and val-new < 1e-7: val = new; break
                                val = new
                            worst = min(worst, val); viol += val < -1e-7
    if verbose: print('comparison with an ordered profile, factor %g: %d descents, %d violations, least value %.4f; excess of the reference at most %.3f of 9/|B psi|^2' % (factor, starts, viol, worst, exc_max))
    return viol

def two_copies(bound):
    """least eigenvalue of K(U) minus the one of K(t), ring of four sites with a chord, weights t_b, |U_b| = t_b (weak bond: bound*t_b)"""
    n = 4; low = np.array([[0., 1.], [0., 0.]]); bonds = [(0, 1, 1.), (1, 2, 1.), (2, 3, 1.), (3, 0, .1), (0, 2, .6)]
    S = [np.kron(np.kron(np.eye(2**i), low), np.eye(2**(2*n-i-1))) for i in range(2*n)]; num = sum(np.diag(a.T@a) for a in S); least = 9.
    pair = {(a, c, y, z): S[a*n+y].T@S[c*n+z] for y, z, t in bonds for a in (0, 1) for c in (0, 1)}
    def lowest(U, mu):
        m = -sum(u[a, c]*pair[a, c, y, z] for (y, z, t), u in zip(bonds, U) for a in (0, 1) for c in (0, 1)); m = m+m.conj().T-np.diag(mu*num)
        return np.linalg.eigvalsh(m)[0]
    for mu in (-1.2, .5):
        e0 = lowest([t*np.eye(2, dtype=complex) for *_, t in bonds], mu)
        for trial in range(24):
            U = []
            for y, z, t in bonds:
                q = np.linalg.qr(rng.normal(size=(2, 2))+1j*rng.normal(size=(2, 2)))[0]
                a = .1*trial; q = q if trial > 8 else np.array([[np.cos(a), 1j*np.sin(a)], [1j*np.sin(a), np.cos(a)]])
                if t < .5 and bound > 1: q = bound*np.eye(2)
                elif bound > 1: q = np.eye(2)
                U.append(t*q)
            least = min(least, lowest(U, mu)-e0)
    return least

def sector_tests():
    w_mult = w_layer = w_step = 0.; conv = 9.
    for R, L, N in ((3, 4, 5), (4, 3, 4), (4, 3, 6)):
        for lam in (0., .1, 1.):
            e, psi, conf, no = energy(R, L, N, lam, 0.); psi = np.abs(psi)
            if lam:
                for p in (.4, 1.):
                    D = [energy(R, L, N, lam, j*p)[0][0]-e[0] for j in (1, 2, 3)]; w_mult = max(w_mult, D[1]/(4*D[0]), D[2]/(9*D[0]))
            conv = min(conv, energy(R, L, N+1, lam, 0.)[0][0]+energy(R, L, N-1, lam, 0.)[0][0]-2*e[0])
            sites = [(k, x) for k in range(1, R+1) for x in range(L)]
            C = {}                                                                                     # <S+_y S-_z>
            for y in sites:
                for z in sites:
                    C[y, z] = sum(psi[no[c]]*psi[no[c-{z} | {y}]] for c in conf if z in c and (y == z or y not in c))
            for k in range(1, R+1):                                                                    # one layer, one lateral direction: bound 2 L
                g = np.array([sum(np.cos(2*np.pi*q*(x-y)/L)*C[(k, x), (k, y)] for x in range(L) for y in range(L))/L for q in range(L)])
                gt = g+1-2*sum(C[(k, x), (k, x)] for x in range(L))/L; a, b = np.minimum(g, gt), np.maximum(g, gt)
                w_layer = max(w_layer, (np.sin(2*np.pi*np.arange(L)/L)**2*a*a*b).sum()/(2*L))
            for y in sites:                                                                            # one step, B' = part of the mean over a layer
                for yp in ((y[0]+1, y[1]), (y[0]-1, y[1]), (y[0], (y[1]+1) % L)):
                    if yp not in sites: continue
                    for i in range(1, R+1):
                        q, qp = [sum(C[s, (i, x)] for x in range(L) if (i, x) not in (y, yp))/L for s in (y, yp)]; w_step = max(w_step, q*q/56/qp)
    print('multiples of a phase: D(j phi)/(j^2 D(phi)) at most %.3f' % w_mult); check(w_mult <= 1+1e-9, 'multiples')
    print('convexity in N with a weak plane: least second difference %.3f' % conv); check(conv > 0, 'convexity')
    print('one layer: weighted sum at most %.4f of its bound' % w_layer); check(w_layer <= 1, 'layer')
    print('one step: (q^2/56)/q\' at most %.4f' % w_step); check(w_step <= 1, 'one step')

def weak_junction(kfactor=1.):
    worst = 0.
    for R, L, N in ((4, 3, 6), (4, 3, 4), (3, 4, 6), (3, 3, 4)):
        e, psi, conf, no = energy(R, L, N, 0., 0.); psi = np.abs(psi); gap = e[1]-e[0]
        M = np.array([[sum(psi[no[c]]*psi[no[c-{(1, z)} | {(R, y)}]] for c in conf if (1, z) in c and (R, y) not in c) for z in range(L)] for y in range(L)])
        kap = np.trace(M)/L; least = np.linalg.eigvalsh((M+M.T)/2)[0]
        if kfactor == 1: print('R=%d L=%d N=%d: gap %.3f, kappa %.4f, Gamma(1,R) %.4f, least eigenvalue of the face matrix %.5f' % (R, L, N, gap, kap, M.mean(), least))
        if 2*N == R*L and R % 2 == 0: check(least > -1e-12 and kap >= M.mean()-1e-12, 'positivity at half filling')
        for f in (.25, .025):
            lam = f*gap/L; e0 = energy(R, L, N, lam, 0.)[0][0]
            for p in (1., 2., np.pi):
                D = energy(R, L, N, lam, p)[0][0]-e0; first = 2*kfactor*kap*lam*L*(1-np.cos(p)); allowed = 2*(lam*L)**2/gap; worst = max(worst, abs(D-first)/allowed)
    if kfactor == 1: print('very weak junction: |D-2 kappa lam A (1-cos phi)| at most %.4f of the allowed 2 (lam A)^2/gap; at lam A = gap/4, phi = pi the allowed error is 1/(8 kappa) of the main term' % worst)
    return worst

if __name__ == '__main__':
    ctl = sys.argv[1:] == ['control']
    if ctl:
        n = 0
        n += comparison(16.) > 0
        q = two_copies(3.); print('two copies, norm 3 t_b on the weak bond: lowest energy changes by %.4f (must be negative)' % q); n += q < -1e-3
        q = weak_junction(.5); print('very weak junction with kappa/2 in the place of kappa: %.2f of the allowed error (must exceed 1)' % q); n += q > 1
        ok = n == 3
    else:
        cross = [l.split()[1:] for l in open(sys.argv[1]) if l.startswith('CROSS')]; dev = 0.
        for c in cross:
            R, L, N = map(int, c[:3]); lam, phi, a, b = map(float, c[3:]); dev = max(dev, abs(energy(R, L, N, lam, phi)[0][0]-a), abs(energy(R, L, N, lam, 0.)[0][0]-b))
        print('energies of the two programs: %d pairs, largest difference below 1e-9: %s' % (len(cross), dev < 1e-9)); check(len(cross) == 5 and dev < 1e-9, 'energies differ')
        check(comparison(.5) == 0, 'comparison')
        q = two_copies(1.); print('two copies with random and with small mixing matrices, |U_b| = t_b: lowest energy never below the one of separate copies: %s' % (q > -1e-10)); check(q > -1e-10, 'two copies')
        sector_tests(); check(weak_junction() <= 1, 'weak junction')
        ok = bad == 0
    mb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)
    if mb > 600: ok = False; print('BAD memory')
    print('RESULT '+(('CONTROLS REFUTED' if ctl else 'PASS') if ok else 'FAIL')); sys.exit(not ok)
