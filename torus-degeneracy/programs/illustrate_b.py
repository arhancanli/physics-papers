# Floating-point illustrations B: the continuum torus, Landau gauge, theta-function orbitals; Theorem 2.4 as an operator inequality.
# Written separately from illustrate_a.py, which is imported only in the part "sampled", to compare spectra.   Not part of any proof.
# usage: python3 -I illustrate_b.py counts|pair|theta|sampled|lens|pullback       last line: RESULT <part> ... OK
import numpy as np, itertools, math, functools, sys, os
import scipy.sparse as sp
pi = math.pi; rng = np.random.default_rng(11); bad = 0
def check(ok, what=''):
    global bad
    if not ok: bad += 1; print('  FAIL', what)
def images(B, L1, L2, j): return sum(math.exp(-B*((m*L1)**2+(n*L2)**2)/(2*j)) for m in range(-60, 61) for n in range(-60, 61))-1   # zeta_j, B = 2 pi phi
def kernel(B, x, y, X, Y): return np.exp(-B*((x-X)**2+(y-Y)**2)/4+.5j*B*(x+X)*(y-Y))                                              # Landau gauge
def orbitals(L1, L2, Nf, t1, t2, x, y):                    # orthonormal basis; f(x+L1,y) = exp(i B L1 y + i t1) f, f(x,y+L2) = exp(i t2) f
    B = 2*pi*Nf/(L1*L2); out = np.zeros((len(x), Nf), complex)
    for j in range(Nf):
        for m in range(-9, 10): k = (2*pi*(j+m*Nf)+t2)/L2; out[:, j] += np.exp(1j*k*y+1j*m*t1-B/2*(x-k/B)**2)
    return out/math.sqrt(B/(2*pi)*L2*math.sqrt(pi/B))
def grid(L1, L2, Nf, k, q=150.):                           # trapezoidal rule, exact up to rounding; weight for phi d^2r
    B = 2*pi*Nf/(L1*L2); h = 2*pi/math.sqrt(q*k*B); n1, n2 = math.ceil(L1/h), math.ceil(L2/h); x, y = np.meshgrid(np.arange(n1)*L1/n1, np.arange(n2)*L2/n2, indexing='ij'); return x.ravel(), y.ravel(), Nf/(n1*n2)
@functools.lru_cache(None)
def fock(d, N): b = list(itertools.combinations_with_replacement(range(d), N)); return b, {s: i for i, s in enumerate(b)}
@functools.lru_cache(8)
def lowering(d, N, k):                                     # all products of k annihilators, stacked
    b, _ = fock(d, N); lo, li = fock(d, N-k); al, ai = fock(d, k); r, c, v = [], [], []
    for j, s in enumerate(b):
        for a in set(itertools.combinations(s, k)):
            t = list(s); w = 1.; n = {i: s.count(i) for i in set(s)}
            for i in a: w *= n[i]; n[i] -= 1; t.remove(i)
            r.append(ai[a]*len(lo)+li[tuple(t)]); c.append(j); v.append(math.sqrt(w))
    return sp.csr_matrix((v, (r, c)), shape=(len(al)*len(lo), len(b)))
def lift(M, d, N, k):                                      # sum over a, b of M[a,b] c_a^* c_b for products of k operators
    C = lowering(d, N, k); M = sp.csr_matrix(np.where(abs(M) > 1e-15, M, 0)); H = (C.T@(sp.kron(M, sp.identity(len(fock(d, N-k)[0])), format='csr')@C)).toarray(); return (H+H.conj().T)/2
def power(A, k):                                           # a_r^k in terms of the products
    al, _ = fock(A.shape[1], k); return np.array([math.factorial(k)/math.prod(math.factorial(a.count(x)) for x in set(a))*np.prod(A[:, list(a)], axis=1) for a in al]).T
def contact(A, w, k): a = power(A, k); return w*(a.conj().T@a)
def H_T(L1, L2, Nf, t1, t2, k, N):
    if N < k: return np.zeros((len(fock(Nf, N)[0]),)*2)
    x, y, w = grid(L1, L2, Nf, k); return lift(contact(orbitals(L1, L2, Nf, t1, t2, x, y), w, k)/math.factorial(k-1), Nf, N, k)
def count(e): n = int((e < 1e-8).sum()); return n, (e[n] if n < len(e) else math.nan)
def periodic(B, L1, L2, t1, t2, x, y, f, R=5):             # sum over g of f(|r-s-g|^2) K(r,s+g) e_g(s)
    K = 0
    for m in range(-R, R+1):
        for n in range(-R, R+1): X, Y = x[None]+m*L1, y[None]+n*L2; K = K+f((x[:, None]-X)**2+(y[:, None]-Y)**2)*kernel(B, x[:, None], y[:, None], X, Y)*np.exp(1j*m*(B*L1*y[None]+t1)+1j*n*t2)
    return K
def C_1(A, w, K, N):                                       # 4 int int K(r,s) a_r^*2 a_s^* a_r a_s^2
    d = A.shape[1]; n = len(A); al, ai = fock(d, 3); X = (A.conj()[:, :, None, None]*A.conj()[:, None, :, None]*A[:, None, None, :]).reshape(n, -1); Y = (A.conj()[:, :, None, None]*A[:, None, :, None]*A[:, None, None, :]).reshape(n, -1)
    Q = 4*w*w*(X.T@K@Y).reshape((d,)*6).transpose(0, 1, 3, 2, 4, 5).reshape(d**3, d**3); S = np.zeros((d**3, len(al)))
    for t, i in enumerate(itertools.product(range(d), repeat=3)): S[t, ai[tuple(sorted(i))]] = 1
    return lift(S.T@Q@S, d, N, 3)
def C_0(A, w, W, N):                                       # int int W(r,s) a_r^*2 a_s^*2 a_s^2 a_r^2
    d = A.shape[1]; al, ai = fock(d, 4); a = power(A, 2); p, _ = fock(d, 2); q = len(p); X = (a.conj()[:, :, None]*a[:, None, :]).reshape(len(A), -1)
    Q = w*w*(X.T@W@X).reshape(q, q, q, q).transpose(0, 2, 1, 3).reshape(q*q, q*q); S = np.zeros((q*q, len(al)))
    for i in range(q):
        for j in range(q): S[i*q+j, ai[tuple(sorted(p[i]+p[j]))]] = 1
    return lift(S.T@Q@S, d, N, 4)
def two(): return rng.uniform(0, 2*pi, 2)
if __name__ == '__main__': part = sys.argv[1]
else: part = ''
if part == 'counts':
    for k, rows in [(2, [(1, 2, 2), (2, 4, 2), (3, 6, 2), (4, 8, 2), (2, 3, 0), (3, 5, 0), (4, 7, 0), (2, 2, 0), (3, 4, 0), (4, 6, 0)]), (3, [(1, 1, 1), (2, 2, 3), (3, 3, 1), (4, 4, 3), (5, 5, 1), (6, 6, 3), (3, 2, 0), (5, 4, 0)])]:
        for N, Nf, want in rows:
            z, g = count(np.linalg.eigvalsh(H_T(1., rng.uniform(.8, 1.5), Nf, *two(), k, N))); check(z == want, 'count'); print('k=%d N=%d N_phi=%d: %d zero-energy states, expected %d; next eigenvalue %.4f' % (k, N, Nf, z, want, g), flush=True)
if part == 'counts':
    z, g = count(np.linalg.eigvalsh(H_T(1., 1., 20, *two(), 2, 3))); check(abs(g-.75) < 1e-3); print('k=2 N=3 N_phi=20: %d zero-energy states; next eigenvalue %.4f (planar value for three particles: 3/4)' % (z, g))
if part == 'pair':
    for Nf, L1, L2 in [(4, 1., 1.), (6, 1., 1.), (8, 1., 1.5), (5, 1., 2.)]:
        e = np.linalg.eigvalsh(H_T(L1, L2, Nf, *two(), 2, 2)); e = e[e > 1e-9]; z = images(2*pi*Nf/(L1*L2), L1, L2, 4); check(len(e) == 2*Nf and e[0] >= 1-z-1e-9 and e[-1] <= 1+z+1e-9, 'pair')
        print('N_phi=%d, side ratio %.1f: rank of V_T %d, zeta_4 = %.6f, (largest-1)/zeta_4 = %.5f, (1-smallest)/zeta_4 = %.5f' % (Nf, L2/L1, len(e), z, (e[-1]-1)/z, (1-e[0])/z))
if part == 'theta':
    om = .13+1.1j; c, d = np.exp(.7j), np.exp(-1.9j)
    def basis(n, c, d, j):                                 # the j-th function of Theta_n(c,d), by its Fourier series
        al = np.log(complex(c))/(2j*pi); a = {j: 1.}
        for l in range(14): k = j+n*l; a[k+n] = a[k]*np.exp(2j*pi*(k+al)*om+1j*pi*n*om)/d; k = j-n*l; a[k-n] = a[k]*d*np.exp(-1j*pi*n*om-2j*pi*(k-n+al)*om)
        return lambda z: sum(v*np.exp(2j*pi*(k+al)*z) for k, v in a.items())
    def th(a, z):
        h = .5 if a < 3 else 0.; s = lambda n: (-1.)**n if a in (1, 4) else 1.
        return sum(s(n)*np.exp(1j*pi*(n+h)**2*om+2j*pi*(n+h)*z) for n in range(-9, 10))
    def zt(z, e=1e-5): return (th(1, z+e)-th(1, z-e))/(2*e*th(1, z))
    def pf(A): return 1. if len(A) == 0 else sum((-1)**(j-1)*A[0, j]*pf(np.delete(np.delete(A, [0, j], 0), [0, j], 1)) for j in range(1, len(A)))
    def jas(z): return np.prod([th(1, z[i]-z[j]) for i in range(len(z)) for j in range(i+1, len(z))])
    def laugh(a): u = basis(2, c, d, a); return lambda z: jas(z)**2*u(sum(z))
    eps = {2: (1, -1), 3: (-1, -1), 4: (-1, 1)}
    def pfaff(a): e = eps[a]; F = basis(1, -e[0]*c, -e[1]*d, 0); return lambda z: pf(np.array([[0 if i == j else th(a, z[i]-z[j])/th(1, z[i]-z[j]) for j in range(len(z))] for i in range(len(z))]))*jas(z)*F(sum(z))
    def odd(q=None):
        F = basis(1, c, d, 0)
        def f(z):
            n = len(z); A = np.zeros((n+1, n+1), complex)
            for i in range(n):
                for j in range(n):
                    if i != j: A[i, j] = (q or zt)(z[i]-z[j])
                A[i, n] = 1; A[n, i] = -1
            return pf(A)*jas(z)*F(sum(z))
        return f
    def defect(f, N, Nf):                                  # quasi-periodicity in z_1 and symmetry, relative errors
        z = rng.uniform(0, 1, N)+rng.uniform(0, 1, N)*om; v = f(z); y = z.copy(); y[0] += 1; r = [abs(f(y)/(c*v)-1)]; y = z.copy(); y[0] += om
        r.append(abs(f(y)/(d*np.exp(-1j*pi*Nf*om-2j*pi*Nf*z[0])*v)-1)); r.append(abs(f(z[::-1])/v-1)); return max(r)
    def order(f, N, m):                                    # order of vanishing when m particles meet
        z = rng.uniform(0, 1, N)+rng.uniform(0, 1, N)*om; w = np.arange(m)*(1+.4j)
        def g(t): y = z.copy(); y[:m] = z[0]+t*w; return abs(f(y))
        return math.log2(g(4e-3)/g(2e-3))
    for name, fs, N, Nf, m in [('product times u_a', [laugh(0), laugh(1)], 3, 6, 2), ('product times u_a', [laugh(0), laugh(1)], 4, 8, 2), ('three Pfaffian states', [pfaff(a) for a in (2, 3, 4)], 4, 4, 3), ('three Pfaffian states', [pfaff(a) for a in (2, 3, 4)], 6, 6, 3), ('bordered Pfaffian', [odd()], 3, 3, 3), ('bordered Pfaffian', [odd()], 5, 5, 3)]:
        e = max(defect(f, N, Nf) for f in fs); o = min(order(f, N, m) for f in fs); pts = [rng.uniform(0, 1, N)+rng.uniform(0, 1, N)*om for _ in range(12)]; M = np.array([[f(p) for p in pts] for f in fs]); M /= abs(M).max(0)[None]; M /= np.linalg.norm(M, axis=1)[:, None]; s = np.linalg.svd(M)[1]
        check(e < 1e-6 and o > 1.9 and s[-1] > 1e-4, name); print('%s, N=%d: error of the periodicity and symmetry < %.0e, order of vanishing %.2f, number of independent states %d' % (name, N, max(e, 1e-7), o, int((s > 1e-4).sum())))
    e = defect(odd(lambda z: th(3, z)/th(1, z)), 3, 3); check(e > .1); print('control, bordered Pfaffian with theta_3/theta_1 in place of the logarithmic derivative: error %.1f' % e)
if part == 'sampled':
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import illustrate_a as A
    th = lambda x: sum(math.exp(-pi*n*n/(2*x)) for n in range(-60, 61))**2
    for a, b, Nf, N, k in [(3, 4, 4, 2, 2), (5, 4, 8, 3, 2), (3, 6, 6, 3, 2), (3, 5, 4, 4, 3), (5, 4, 5, 5, 3)]:
        t1, t2 = two(); z = np.array([(x, y) for x in range(a) for y in range(b)], float); V = orbitals(a, b, Nf, -t1, -t2, z[:, 0], z[:, 1]); g, u = np.linalg.eigh(V.conj().T@V*Nf/(a*b)); phi = Nf/(a*b); check(2-th(phi)-1e-9 <= g[0] and g[-1] <= th(phi)+1e-9, 'frame')
        e1 = np.linalg.eigvalsh(lift(contact(V@u/np.sqrt(g*a*b/Nf), 1., k)/math.factorial(k), Nf, N, k)); e2 = np.linalg.eigvalsh(A.projected(A.band(a, b, Nf, t1, t2)[3][:, :Nf], N, k)); r = abs(e1-e2).max(); check(r < 1e-8, 'spectra')
        print('%dx%d N_phi=%d N=%d k=%d: frame operator in [%.4f, %.4f], bounds [%.4f, %.4f]; spectra of the projected model from A and B differ by less than %.0e' % (a, b, Nf, N, k, g[0], g[-1], 2-th(phi), th(phi), max(r, 1e-12)), flush=True)
if part == 'lens':
    b = 1.7; u = np.linspace(-12, 12, 1001); h2 = (u[1]-u[0])**2; X, Y = np.meshgrid(u, u)
    for r, s in [((.3, .2), (-.5, .9)), ((0., 1.1), (.4, 0.))]:
        D = (r[0]-s[0])**2+(r[1]-s[1])**2; gr, gs = kernel(b, *r, X, Y), kernel(b, *s, X, Y); I = [(abs(gr)**4).sum()*h2/(pi/b), (abs(gr)**4*abs(gs)**4).sum()*h2/(pi/(2*b)*math.exp(-b*D/2)), (abs(gr)**2*abs(gs)**2*gr.conj()*gs*kernel(b, *r, *s)).sum()*h2/(2*pi/(3*b)*math.exp(-2*b*D/3))]
        e = max(abs(x-1) for x in I); check(e < 1e-9, 'integrals'); print('the three Gaussian integrals of Section 8: relative error < %.0e' % max(e, 1e-12))
    for Nf, L1, L2 in [(6, 1., 1.), (7, 1., 1.5)]:
        B = 2*pi*Nf/(L1*L2); t = two(); x, y, w = grid(L1, L2, Nf, 4); A = orbitals(L1, L2, Nf, *t, x, y); z2, z4 = images(B, L1, L2, 2), images(B, L1, L2, 4)
        for N, D in ((3, .75), (4, .5347))[:2 if Nf == 6 else 1]:   # planar gaps: 3/4 for three particles (computed), 0.5347 as stated
            H = H_T(L1, L2, Nf, *t, 2, N); C1 = C_1(A, w, periodic(B, L1, L2, *t, x, y, lambda q: 1.), N); C0 = C_0(A, w, np.ones((len(x),)*2), N) if N > 3 else 0*H; C2 = H@H-C0-C1; m = [np.linalg.eigvalsh(C2-(1-z4)*H)[0]]
            for mu in (.02, .3, 2.):
                b = mu*B; T = images(b, L1, L2, 1)+1; Cp = C_1(A, w, periodic(B, L1, L2, *t, x, y, lambda q: np.exp(-2*b*q/3)), N); W = sum(np.exp(-b*((x[:, None]-x[None]-i*L1)**2+(y[:, None]-y[None]-j*L2)**2)/2) for i in range(-9, 10) for j in range(-9, 10)); C0p = C_0(A, w, W, N) if N > 3 else 0*H
                E = C1-Cp; Q = 64*(1+z2)*mu/(3+8*mu)*H+32*mu*(1+z4)/(3*math.e*(1-z2))*C0; m += [np.linalg.eigvalsh(3/(4*(1+mu)*T)*C0p+Cp+1.5*T*(1-D)*H)[0], np.linalg.eigvalsh(Q-E)[0], np.linalg.eigvalsh(Q+E)[0], np.linalg.eigvalsh(T*C0-C0p)[0]]
            check(min(m) > -1e-8, 'inequality'); print('N_phi=%d, side ratio %.1f, N=%d, three values of mu: all inequalities of Section 8 hold (least eigenvalue > -1e-8)' % (Nf, L2/L1, N), flush=True)
if part == 'pullback':                                     # W_R as a matrix from the torus to the plane, the planar operator pulled back, averaged over R
    for Nf, L1, L2, mu, N in [(3, 1., 1., 3., 2), (3, 1., 1., 3., 3)]:
        mm = 26; B = 2*pi*Nf/(L1*L2); b = mu*B; Bp = B+b; t = two(); st, _ = fock(Nf, N); al = [sorted(set(itertools.permutations(s))) for s in st]; h = 2*pi/math.sqrt(150*Bp); R = math.sqrt(80/b); q = np.arange(-R, R+h, h); gx, gy = [v.ravel() for v in np.meshgrid(q, q, indexing='ij')]; keep = gx**2+gy**2 < R*R; gx, gy = gx[keep], gy[keep]
        F = np.array([[math.sqrt(math.comb(M, a)/2.**M) if 0 <= M-a <= mm and a <= M else 0. for a in range(mm+1)] for M in range(2*mm+1)]); Phi = np.zeros((2*mm+1, mm+1, mm+1)); P1 = P2 = 0; n1, n2 = 13, 14
        for M in range(2*mm+1):
            for a in range(max(0, M-mm), min(M, mm)+1): Phi[M, a, M-a] = F[M, a]
        for i in range(n1):
            for j in range(n2):
                X, Y = i*L1/n1, j*L2/n2; x, y = X+gx, Y+gy; f = kernel(b, x, y, X, Y)[:, None]*orbitals(L1, L2, Nf, *t, x, y); z = math.sqrt(Bp/2)*(gx+1j*gy); ph = [kernel(Bp, x, y, X, Y)]
                for m in range(1, mm+1): ph.append(ph[-1]*z/math.sqrt(m))
                W = (np.array(ph).conj()@f)*Bp*h*h/(2*pi)
                if N == 2: V = np.array([sum(np.outer(W[:, p[0]], W[:, p[1]]) for p in ps)/math.sqrt(len(ps)) for ps in al]); q2 = np.einsum('Mab,sab->Ms', Phi, V); P1 = P1+q2.conj().T@q2
                else:
                    V = np.zeros((mm+1,)*3+(len(st),), complex)
                    for s, ps in enumerate(al):
                        for p in ps: V[..., s] += np.einsum('a,b,c->abc', W[:, p[0]], W[:, p[1]], W[:, p[2]])/math.sqrt(len(ps))
                    G = np.einsum('Mab,Mcs->abcs', Phi, np.einsum('Mab,abcs->Mcs', Phi, V)); G = G+G.transpose(2, 0, 1, 3)+G.transpose(1, 2, 0, 3); dot = lambda a, c: np.tensordot(a.conj(), c, axes=([0, 1, 2],)*2); P2 = P2+dot(G, G)-dot(V, G)
        dA = L1*L2/(n1*n2)
        if N == 2: w = (1+mu)*pi/b*H_T(L1, L2, Nf, *t, 2, 2); e = abs(P1*dA-w).max()/abs(w).max(); check(e < 1e-6); print('two particles: integral over R of the pulled-back planar H against kappa (pi/b) H_T: relative error < %.0e' % max(e, 1e-12))
        else:
            x, y, w = grid(L1, L2, Nf, 8); A = orbitals(L1, L2, Nf, *t, x, y); r = [abs(P2*dA/((1+mu)**2*2*pi/(3*b))-C_1(A, w, periodic(B, L1, L2, *t, x, y, lambda q: np.exp(-s*b*q)), 3)).max() for s in (2/3, 1/2)]; r = [v/abs(P2*dA/((1+mu)**2*2*pi/(3*b))).max() for v in r]; check(r[0] < 1e-6 and r[1] > 1e-3)
            print('three particles: C_1 against the kernel K exp(-2 b d^2/3): relative error < %.0e; control with exp(-b d^2/2): %.2f' % (max(r[0], 1e-12), r[1]))
if part: print('RESULT', part, 'failures', bad, 'OK' if not bad else 'FAIL'); sys.exit(bool(bad))
