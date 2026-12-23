# Floating-point illustrations A: the lattice torus L1 x L2, hopping summed over all images, symmetric gauge, arbitrary twist.
# Not part of any proof.   usage: python3 -I illustrate_a.py band|two|three|chern|wrong       last line: RESULT <part> ... OK
import numpy as np, itertools, math, sys
import scipy.sparse as sp, scipy.sparse.linalg as sla
pi = math.pi; rng = np.random.default_rng(5); bad = 0
def theta(x): return sum(math.exp(-pi*n*n/(2*x)) for n in range(-60, 61))**2
def check(ok, what=''):
    global bad
    if not ok: bad += 1; print('  FAIL', what)
def hopping(L1, L2, Nf, t1, t2, R=3, signs=True):          # J_T(z,z') = sum over g of J(z,z'+g) e_g(z'), conventions of Section 1.3 of the paper
    phi = Nf/(L1*L2); X = np.array([(x, y) for x in range(L1) for y in range(L2)], float); J = 0
    for m in range(-R, R+1):
        for n in range(-R, R+1):
            g = np.array([m*L1, n*L2], float); Y = X+g; d = X[:, None]-Y[None]
            s = (-1.)**np.rint(d[..., 0]+d[..., 1]+d[..., 0]*d[..., 1]) if signs else 1.
            wedge = X[:, None, 0]*Y[None, :, 1]-X[:, None, 1]*Y[None, :, 0]
            e = np.exp(1j*(pi*Nf*m*n-m*t1-n*t2)+1j*pi*phi*(g[0]*X[:, 1]-g[1]*X[:, 0]))
            J = J+s*np.exp(-pi/2*(1-phi)*(d**2).sum(-1)-1j*pi*phi*wedge)*e[None]
    return phi, J
def band(L1, L2, Nf, t1, t2, **k):
    phi, J = hopping(L1, L2, Nf, t1, t2, **k); check(abs(J-J.conj().T).max() < 1e-10, 'J_T not hermitian'); e, v = np.linalg.eigh((J+J.conj().T)/2); return phi, J, e, v
def states(m, N): return list(itertools.combinations_with_replacement(range(m), N))
def lower(vecs, N, k):                                     # z -> matrix of (sum_j vecs[z,j] c_j)^k from N to N-k bosons
    m = vecs.shape[1]; B = [states(m, n) for n in range(N-k, N+1)]; ix = [{b: i for i, b in enumerate(x)} for x in B]; ops = []
    for n in range(k, 0, -1):
        r, c, mo, am = [], [], [], []
        for i, b in enumerate(B[n]):
            for j in set(b): q = list(b); q.remove(j); r.append(ix[n-1][tuple(q)]); c.append(i); mo.append(j); am.append(math.sqrt(b.count(j)))
        ops.append((r, c, np.array(mo), np.array(am), (len(B[n-1]), len(B[n]))))
    def f(z):
        M = None
        for r, c, mo, am, sh in ops: A = sp.csr_matrix((am*vecs[z, mo], (r, c)), shape=sh); M = A if M is None else A@M
        return M
    return f, len(B[-1])
def projected(v, N, k):
    if N < k: return np.zeros((len(states(v.shape[1], N)),)*2)
    f, d = lower(v, N, k); H = np.zeros((d, d), complex)
    for z in range(len(v)): M = f(z); H += (M.conj().T@M).toarray()
    return H/math.factorial(k)
def full(J, N, k, U):
    m = len(J); B = states(m, N); ix = {b: i for i, b in enumerate(B)}; r, c, a = [], [], []
    for i, b in enumerate(B):
        occ = {j: b.count(j) for j in set(b)}
        if U < math.inf: r.append(i); c.append(i); a.append(U*sum(math.comb(o, k) for o in occ.values()))
        for j, o in occ.items():
            q = list(b); q.remove(j)
            for l in range(m): r.append(ix[tuple(sorted(q+[l]))]); c.append(i); a.append(J[l, j]*math.sqrt(o*(q.count(l)+1)))
    H = sp.csr_matrix((a, (r, c)), shape=(len(B), len(B)))
    if U == math.inf: keep = [i for i, b in enumerate(B) if max(map(b.count, b)) < k]; H = H[keep][:, keep]
    return H
def low(H): return np.linalg.eigvalsh(H.toarray() if sp.issparse(H) else H)
def count(e): n = int((e < 1e-8).sum()); return n, (e[n] if n < len(e) else math.nan)
def table(cases, k, expect):
    for a, b, N, Nf in cases:
        t1, t2 = rng.uniform(0, 2*pi, 2); phi, J, e, v = band(a, b, Nf, t1, t2); H = [projected(v[:, :Nf], N, k)]
        if math.comb(a*b+N-1, N) < 3100: H += [full(J, N, k, 1.), full(J, N, k, math.inf)]
        r = [count(low(h)) for h in H]; check(all(z == expect(N, Nf) for z, _ in r), 'count')
        print('%dx%d N=%d N_phi=%d flux %.4f twist (%.4f, %.4f): ' % (a, b, N, Nf, phi, t1, t2)+' | '.join('%s %d zero, next %.4f' % (n, z, g) for n, (z, g) in zip(('projected', 'U=t', 'hard'), r)), flush=True)
def chern(frame, M):
    F = [[frame(2*pi*(i+.31)/M, 2*pi*(j+.17)/M) for j in range(M)] for i in range(M)]; s = 0; ph = lambda A, B: np.linalg.det(A.conj().T@B)
    for i in range(M):
        for j in range(M):
            a, b, c, d = F[i][j], F[(i+1) % M][j], F[(i+1) % M][(j+1) % M], F[i][(j+1) % M]; s += np.angle(ph(a, b)*ph(b, c)*ph(c, d)*ph(d, a))
    return s/(2*pi)
if __name__ == '__main__':
    part = sys.argv[1]
    if part == 'band':
        for a, b, Nf in [(3, 4, 4), (4, 4, 4), (3, 6, 6), (4, 6, 8), (5, 4, 8), (5, 5, 7), (4, 6, 5), (5, 7, 11), (7, 5, 17), (6, 6, 16), (6, 4, 2), (1, 7, 3)]:
            t1, t2 = rng.uniform(0, 2*pi, 2); phi, J, e, v = band(a, b, Nf, t1, t2, R=3 if a > 1 else 9); beta = (2-theta(1-phi))/(1-phi); p = (abs(v[:, :Nf])**2).sum(1)
            check(abs(e[:Nf]).max() < 1e-9 and e[Nf] >= beta-1e-9, 'band'); print('%dx%d N_phi=%d flux %.4f: |band energies| <= %.0e, next level %.4f >= %.4f, P(z,z)-flux in [%+.4f, %+.4f]' % (a, b, Nf, phi, max(abs(e[:Nf]).max(), 1e-14), e[Nf], beta, p.min()-phi, p.max()-phi))
    if part == 'two':
        table([(3, 4, 2, 4), (4, 4, 2, 4), (2, 5, 2, 4), (3, 6, 3, 6), (4, 6, 3, 6), (3, 5, 3, 6), (4, 6, 4, 8), (4, 5, 4, 8)], 2, lambda N, Nf: 2)
        print('fewer flux quanta, or one more particle: no zero-energy state'); table([(3, 4, 2, 3), (3, 5, 3, 5), (5, 5, 4, 7), (5, 5, 4, 6), (3, 4, 3, 4), (3, 6, 4, 6)], 2, lambda N, Nf: 0)
    if part == 'three':
        table([(3, 3, 2, 2), (3, 4, 3, 3), (3, 6, 3, 3), (4, 4, 4, 4), (3, 5, 4, 4), (5, 5, 5, 5), (4, 5, 5, 5), (5, 5, 6, 6)], 3, lambda N, Nf: 3 if N % 2 == 0 else 1)
        print('one flux quantum less, N odd: no zero-energy state'); table([(3, 4, 3, 2), (4, 5, 5, 4)], 3, lambda N, Nf: 0)
    if part == 'chern':
        for a, b, Nf in [(3, 4, 4), (4, 4, 4), (5, 4, 8), (3, 5, 4)]:
            C = chern(lambda p, q: band(a, b, Nf, p, q)[3][:, :Nf], 9); check(abs(C-1) < 1e-6); print('band %dx%d N_phi=%d: C = %+.6f' % (a, b, Nf, C))
        def ground(a, b, N, k, Nf, nz, U):
            def f(p, q): w, u = np.linalg.eigh(full(band(a, b, Nf, p, q)[1], N, k, U).toarray()); check(w[nz-1] < 1e-8 < w[nz]); return u[:, :nz]
            return f
        for a, b, N, k, Nf, nz, U in [(3, 4, 2, 2, 4, 2, 1.), (4, 4, 2, 2, 4, 2, 1.), (3, 4, 2, 2, 4, 2, math.inf), (3, 3, 2, 3, 2, 3, 1.), (3, 4, 3, 3, 3, 1, 1.)]:
            C = chern(ground(a, b, N, k, Nf, nz, U), 9); check(abs(C-nz*N/Nf) < 1e-6); print('%d-body, U=%s, %dx%d N=%d N_phi=%d: rank %d, C = %+.6f, expected %d' % (k, U, a, b, N, Nf, nz, C, nz*N//Nf), flush=True)
    if part == 'wrong':
        e = band(3, 4, 4, .1, .2, signs=False)[2]; print('hopping without the signs s: spread of the four lowest levels %.3f' % (e[3]-e[0])); check(e[3]-e[0] > .05)
        for a, b in [(2, 4), (3, 4), (4, 4)]:                  # flux 1/2, twist with 2 theta_i = pi L_i: one more state than in the continuum
            Nf = a*b//2; r = [count(low(projected(band(a, b, Nf, *t)[3][:, :Nf], 2, 2)))[0] for t in ((pi*a/2, pi*b/2), (.4, 1.1))]; free = Nf*(Nf+1)//2-2*Nf
            print('flux 1/2, %dx%d, two particles: %d zero-energy states at the special twist, %d at another twist, %d in the continuum' % (a, b, r[0], r[1], free)); check(r == [free+1, free])
        for a, b, N in [(3, 4, 3), (4, 4, 4)]:
            r = [count(low(projected(band(a, b, 2*N, *t)[3][:, :2*N], N, 2)))[0] for t in ((pi*a/2, pi*b/2), (.4, 1.1))]; check(r == [2, 2]); print('flux 1/2, %dx%d, filling 1/2, %d particles: %d and %d zero-energy states' % (a, b, N, *r))
    print('RESULT', part, 'failures', bad, 'OK' if not bad else 'FAIL'); sys.exit(bool(bad))
