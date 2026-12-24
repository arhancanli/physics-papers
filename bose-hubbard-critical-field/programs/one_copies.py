"""Set one, program 3. Floating point, small graphs, no part of a proof.
(1) Lemma 3.1: random matrices of norm <= 1 on the bonds, random repulsions at the sites, random functions W of the total occupations: lowest
    eigenvalue and trace of exp(-beta K) with M particles against the case of unit matrices.
(2) Lemma 3.2 (two states in two fields): random states on a bond and a triangle, at most 4 bosons.
(3) Lemma 3.3: E_N is convex in N, on graphs with different hopping amplitudes and repulsions.
(4) Lemma 7.2 and (7.5): exact ground states of a ring of 3, two copies: inequality (7.2) for random Y and f, and the sum rule for M_p.
Controls that must fail, without random numbers: different potentials in the two copies and the exchange matrix on a bond; the factor 5 on the right
side of Lemma 3.2 for two coherent states on the cube (a formula); one half of the right side of (7.2) for Y = W (stored f)."""
import resource, sys, time
import numpy as np
rng = np.random.default_rng(20261224); t0 = time.time()


def basis(m, n):
    return [(n,)] if m == 1 else [(k,)+r for k in range(n+1) for r in basis(m-1, n-k)]


def move(S, ix, i, j):                                                 # a_i^* a_j on a list of configurations
    m = np.zeros((len(S),)*2)
    for k, c in enumerate(S):
        if c[j]:
            r = list(c); f = r[j]; r[j] -= 1; r[i] += 1; m[ix[tuple(r)], k] = np.sqrt(f*r[i])
    return m


def contraction(kind):
    u, _, w = np.linalg.svd(rng.normal(size=(2, 2))+1j*rng.normal(size=(2, 2)))
    if kind == 0:
        return u@w
    if kind == 1:
        return u@np.diag(rng.random(2))@w
    if kind == 2:
        return np.array([[0, 1], [1, 0]])*np.exp(2j*np.pi*rng.random())
    a = rng.random()*np.pi
    return np.array([[np.cos(a), np.sin(a)], [-np.sin(a), np.cos(a)]])


class Two:                                                             # two copies, mode (copy a, site x) -> a*n+x
    def __init__(s, n, M, bonds):
        s.S = basis(2*n, M); s.ix = {c: i for i, c in enumerate(s.S)}; o = np.array(s.S, float); s.n1, s.n2 = o[:, :n], o[:, n:]; s.t = s.n1+s.n2
        s.h = [[move(s.S, s.ix, a*n+x, c*n+y) for a in (0, 1) for c in (0, 1)] for x, y in bonds]

    def K(s, R, diag):
        m = np.diag(diag).astype(complex)
        for b, r in enumerate(R):
            h = sum(r[a, c]*s.h[b][2*a+c] for a in (0, 1) for c in (0, 1)); m -= h+h.conj().T
        return m


graphs = [(2, [(0, 1)], 5), (3, [(0, 1), (1, 2)], 4), (3, [(0, 1), (1, 2), (0, 2)], 3), (4, [(0, 1), (1, 2), (2, 3), (0, 3)], 3)]
cache = {}; dE = dZ = 9e9; one = np.eye(2)
for case in range(800):
    g = case % 4; n, bonds, mm = graphs[g]; M = int(rng.integers(2, mm+1)); X = cache.setdefault((g, M), None) or cache.__setitem__((g, M), Two(n, M, bonds)) or cache[g, M]
    u = 10**rng.uniform(-1, 2, n); q = rng.normal(size=(n, n))*rng.choice([0, 1])
    diag = (X.n1*(X.n1-1)+X.n2*(X.n2-1))@u/2-X.t@(2*rng.normal(size=n))+np.einsum('ki,ij,kj->k', X.t, q, X.t)
    e = np.linalg.eigvalsh(X.K([contraction(int(rng.integers(4))) for _ in bonds], diag)); f = np.linalg.eigvalsh(X.K([one]*len(bonds), diag)); beta = rng.choice([.3, 1, 3])
    dE = min(dE, e[0]-f[0]); dZ = min(dZ, 1-np.exp(-beta*(e-f[0])).sum()/np.exp(-beta*(f-f[0])).sum())
X = Two(2, 2, [(0, 1)]); D = 21/2*(X.n1*(X.n1-1)+X.n2*(X.n2-1)).sum(1)-X.n1.sum(1)+X.n2.sum(1)
c1 = np.linalg.eigvalsh(X.K([np.array([[0, 1], [1, 0]])], D))[0]-np.linalg.eigvalsh(X.K([one], D))[0]
print(f'(1) smallest E(R)-E(1) {dE:.1e}, smallest 1-Z(R)/Z(1) {dZ:.1e}; control with different potentials {c1:+.4f} (must be < 0)', flush=True)
# (2)
big = 0; cnt = 0
for n, bonds in ((2, [(0, 1)]), (3, [(0, 1), (1, 2), (0, 2)])):
    S = [c for k in range(5) for c in basis(n, k)]; ix = {c: i for i, c in enumerate(S)}; o = np.array(S, float); h = [move(S, ix, x, y) for x, y in bonds]; a = []
    for x in range(n):
        m = np.zeros((len(S),)*2)
        for k, c in enumerate(S):
            if c[x]:
                r = list(c); r[x] -= 1; m[ix[tuple(r)], k] = np.sqrt(c[x])
        a.append(m)
    for _ in range(700):
        U = 10**rng.uniform(-1, 1.4); mu = rng.uniform(-2, 0.3); d = (U/2*o*(o-1)-mu*o).sum(1); A = rng.uniform(-3, 3, len(bonds))
        H = lambda A: np.diag(d).astype(complex)-sum(np.exp(1j*t)*m+np.exp(-1j*t)*m.T for t, m in zip(A, h))
        H0 = H(0*A); N = o.sum(1); low = [np.linalg.eigvalsh(H0[np.ix_(N == k, N == k)])[0] for k in range(5)]; E0 = min(low); tot = 0; v = []; nx = 0
        if low[4] == E0:                                               # the cut of the particle number is too low
            continue
        th = rng.uniform(-np.pi, np.pi, n)*rng.choice([.3, 1])         # states: ground states with a source, that is, close to coherent states
        for B in (A, 0*A):
            G = H(B); J = sum(np.exp(1j*t)*m for t, m in zip(th if B is A else 0*th, a))*rng.uniform(.1, 3); p = np.linalg.eigh(G-J-J.conj().T)[1][:, 0]
            p = p+rng.choice([0, .1])*(rng.normal(size=len(S))+1j*rng.normal(size=len(S)))*.6**N; p /= np.linalg.norm(p)
            tot += np.vdot(p, G@p).real; v.append([np.vdot(p, m@p) for m in a]); nx = nx+abs(p)**2@o
        r = sum(abs(v[0][x]*np.conj(v[1][y])-np.exp(1j*A[b])*v[0][y]*np.conj(v[1][x]))**2/(nx[x]+nx[y]) for b, (x, y) in enumerate(bonds)); big = max(big, r/(tot-2*E0)); cnt += 1
al = .1; mu = -3.; U = .01; E0 = 0.                                    # cube, coherent states al (-1)^x and al, A = 0; E(0) = 0 at mu = -3 because H >= 0 there
left = 16*(-mu*al**2+U/2*al**4)-2*E0; right = 12*4*al**4/(4*al**2); c2 = left-5*right
print(f'(2) {cnt} pairs of states: largest right side/left side {big:.3f}; control with the factor 5 {c2:+.4f} (must be < 0)', flush=True)
# (3)
cv = 9e9
for _ in range(60):
    n = 4; bonds = [(0, 1), (1, 2), (2, 3), (0, 3)][:int(rng.integers(3, 5))]; t = 10**rng.uniform(-1, .5, len(bonds)); u = 10**rng.uniform(-1, 1.5, n); E = []
    for k in range(5):
        S = basis(n, k); ix = {c: i for i, c in enumerate(S)}; o = np.array(S, float); H = np.diag((o*(o-1))@u/2)
        for w, (x, y) in zip(t, bonds):
            m = move(S, ix, x, y); H -= w*(m+m.T)
        E.append(np.linalg.eigvalsh(H)[0])
    cv = min(cv, np.diff(E, 2).min())
print(f'(3) smallest second difference of E_N: {cv:.4f} (must be >= 0)', flush=True)
# (4) ring of 3, copies with N = 2 each
n = 3; S = [c for k in range(5) for c in basis(n, k)]; ix = {c: i for i, c in enumerate(S)}; o = np.array(S, float); a = []
for x in range(n):
    m = np.zeros((len(S),)*2)
    for k, c in enumerate(S):
        if c[x]:
            r = list(c); r[x] -= 1; m[ix[tuple(r)], k] = np.sqrt(c[x])
    a.append(m)
I = np.eye(len(S)); keep = 0; q3 = 0; sumrule = 0; c3 = 9e9
hop = sum(a[x].T@a[(x+1) % 3] for x in range(3)); hop = hop+hop.T; nt = o.sum(1)
for U in (1., 6., 21.5):
    E = [np.linalg.eigvalsh((np.diag(U/2*(o*(o-1)).sum(1))-hop)[np.ix_(nt == k, nt == k)])[0] for k in range(4)]; mu = (E[3]-E[1])/2; H = np.diag((U/2*o*(o-1)-mu*o).sum(1))-hop
    i = np.nonzero(nt == 2)[0]; w, V = np.linalg.eigh(H[np.ix_(i, i)]); p = np.zeros(len(S)); p[i] = V[:, 0]; av = lambda M: p@(M@p); rho = 2/3
    for k in range(3):
        P = 2*np.pi*k/3; A = sum(np.exp(-1j*P*x)*a[x] for x in range(3))/3**.5; Ad = A.conj().T; co = lambda M: H@M-M@H
        sumrule = max(sumrule, abs(av(Ad@co(A)+A@co(Ad))-(2*U*rho-mu-2*np.cos(P))))
    W2 = lambda M1, M2: np.vdot(p, M1@p)*np.vdot(p, M2@p)              # <M1 (copy 1) M2 (copy 2)>
    Psi = np.outer(p, p)                                               # vector in copy 1 x copy 2 as a matrix
    left_ = lambda M, X: M@X; right_ = lambda M, X: X@M.T

    def act(eta, X):                                                   # i sum eta_xy (a1x^* a2y + a2x^* a1y) X
        Z = 0
        for x in range(3):
            for y in range(3):
                if eta[x, y]:
                    Z = Z+eta[x, y]*(a[x].T@X@a[y].T+a[y]@X@a[x])
        return 1j*Z
    KK = lambda X: H@X+X@H.T; e2 = 2*(p@(H@p)); G = av(a[0].T@a[1])
    f0 = np.array([1., -1., 0.])
    for t in range(120):
        f = f0 if t == 0 else rng.normal(size=3); W = np.zeros((3, 3))
        for b in range(3):
            W[b, (b+1) % 3] += f[b]; W[(b+1) % 3, b] -= f[b]
        h = rng.normal(size=(3, 3)); eta = W if t == 0 else h-h.T
        X = act(eta, Psi); dc = 2*(np.vdot(X, KK(X)).real-e2*np.vdot(X, X).real); an = 2*np.vdot(X, act(W, Psi)).real; r = an**2/(dc*(f@f)*4*G)
        q3 = max(q3, r)
        if t == 0 and U == 1.:
            c3 = .5-r
print(f'(4) sum rule, error {sumrule:.1e}; largest left side/right side of (7.2) {q3:.4f}; control with half of the right side {c3:+.3f} (must be < 0)')
for k, v in (('E', dE), ('Z', dZ), ('two_states', big), ('convex', cv), ('sumrule', sumrule), ('L2', q3), ('control_potentials', c1), ('control_factor5', c2), ('control_half', c3)):
    print('VALUE', k, f'{v:.4g}')
ok = dE > -1e-9 and dZ > -1e-9 and big <= 1 and cv > -1e-10 and sumrule < 1e-9 and q3 <= 1+1e-9 and c1 < -.3 and c2 < -.05 and c3 < 0
print('RESULT', 'PASS' if ok else 'FAIL', 'seconds', round(time.time()-t0), 'MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//(2**20 if sys.platform == 'darwin' else 2**10))
sys.exit(0 if ok else 1)
