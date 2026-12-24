"""Set one, program 5: the reference state of Lemma 4.1. Floating point, no part of a proof.
(1) The double commutator [S*, [H, S]], S = sum_x S^-_x, against the formula (4.2): sum over bonds of 2 T_b - 2 Z_x Z_y plus sum_x mu_x Z_x,
    Z_x = 2 n_x - 1, on five graphs, with a different potential at each site. The largest eigenvalue of 2 T_b - 2 Z_x Z_y is 4.
(2) The exact excess energy of the reference state phi against the bound (12 + |mu|)/(2 a_0): on the 2x2x2 torus, where two bonds join each
    pair of neighbours, for 23 values of mu; on the 3x3x3 torus with N = 1, 2, 3, 4 particles, for the smallest and the largest mu for which
    the ground state with N particles is a ground state of H_mu(0).
Controls that must fail: 3.9 in the place of 4 in (1), one tenth of the bound in (2)."""
import itertools, resource, sys, time
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
rng = np.random.default_rng(11); t0 = time.time()
def low(n):
    c = np.arange(1 << n); out = []
    for x in range(n):
        k = c[c >> x & 1 == 1]; out.append(sp.csr_matrix((np.ones(len(k)), (k ^ (1 << x), k)), shape=(1 << n, 1 << n)))
    return out
def torus(L):
    ix = lambda a: (a[0] % L)*L*L+(a[1] % L)*L+a[2] % L
    return L**3, [(ix(a), ix([a[j]+(i == j) for j in range(3)])) for a in itertools.product(range(L), repeat=3) for i in range(3)]
com = lambda a, b: a@b-b@a
# (1)
err = 0; bond = 0
for name, (n, E) in {'one bond': (2, [(0, 1)]), 'two bonds on two sites': (2, [(0, 1), (1, 0)]), 'triangle with a tail': (4, [(0, 1), (1, 2), (2, 0), (2, 3)]),
                     'star with 5 arms': (6, [(0, i) for i in range(1, 6)]), '2x2x2 torus': torus(2)}.items():
    S = low(n); mu = rng.normal(size=n)*3; tot = sum(S); Z = [com(s.T, s) for s in S]
    T = [S[x].T@S[y]+S[y].T@S[x] for x, y in E]; H = -sum(T)-sum(m*(s.T@s) for m, s in zip(mu, S))
    F = sum(2*t-2*Z[x]@Z[y] for t, (x, y) in zip(T, E))+sum(m*z for m, z in zip(mu, Z))
    err = max(err, abs(com(tot.T, com(H, tot))-F).max())
    if n == 2 and len(E) == 1: bond = np.linalg.eigvalsh((2*T[0]-2*Z[0]@Z[1]).toarray())[-1]
print(f'(1) error of the formula on five graphs {err:.1e}; largest eigenvalue of one bond term {bond:.6f}', flush=True)
# (2) sectors with N particles
def configurations(n, N): return np.sort(np.array([sum(1 << i for i in c) for c in itertools.combinations(range(n), N)], dtype=np.int64))
def hop(C, E):
    r = []; k = []
    for x, y in E:
        for a, b in ((x, y), (y, x)):
            j = np.nonzero((C >> b & 1 == 1) & (C >> a & 1 == 0))[0]; r.append(np.searchsorted(C, C[j] ^ (1 << a) ^ (1 << b))); k.append(j)
    r = np.concatenate(r); k = np.concatenate(k); return -sp.csr_matrix((np.ones(len(r)), (r, k)), shape=(len(C),)*2)
def ground(M):
    if M.shape[0] < 60: w, V = np.linalg.eigh(M.toarray()); return w[0], V[:, 0]
    w, V = sl.eigsh(M, k=1, which='SA', v0=np.ones(M.shape[0]), tol=1e-12); return w[0], V[:, 0]
def sector_data(n, E, Nmax):
    en = [0.]; ex = [None]; C0 = configurations(n, 0); H0 = sp.csr_matrix((1, 1))
    for N in range(1, Nmax+1):
        C = configurations(n, N); H = hop(C, E) if N < n else sp.csr_matrix((1, 1)); e, psi = ground(H); psi = psi*np.sign(psi.sum()); assert psi.min() > 0
        v = np.zeros(len(C0))
        for x in range(n): j = np.nonzero(C >> x & 1)[0]; np.add.at(v, np.searchsorted(C0, C[j] ^ (1 << x)), psi[j])
        a0 = v@v/n; v /= np.linalg.norm(v); en.append(e); ex.append((a0, v@(H0@v))); C0, H0 = C, H       # a_0 and <psi', H_0(0) psi'>
    return en, ex
worst = 0; rows = 0
n, E = torus(2); en, ex = sector_data(n, E, n)
for mu in np.linspace(-5.5, 5.5, 23):
    N = int(np.argmin([e-mu*k for k, e in enumerate(en)])); a0, h = ex[N]; exc = (h-en[N]+mu)/2; r = exc/((12+abs(mu))/(2*a0)); worst = max(worst, r); rows += 1
    if round(mu*2) % 5 == 0: print(f'(2) 2x2x2 torus mu {mu:+.1f} N {N} a_0 {a0:.4f}: excess energy {exc:.4f}, bound {(12+abs(mu))/(2*a0):.4f}, ratio {r:.3f}', flush=True)
    assert exc > -1e-10
n, E = torus(3); en, ex = sector_data(n, E, 5)
for N in range(1, 5):
    a0, h = ex[N]; lo, hi = en[N]-en[N-1], en[N+1]-en[N]; assert -6-1e-9 <= lo <= hi <= 6
    for mu in (lo, hi):
        exc = (h-en[N]+mu)/2; r = exc/((12+abs(mu))/(2*a0)); worst = max(worst, r); rows += 1; assert exc > -1e-9
        print(f'(2) 3x3x3 torus N {N} mu {mu:+.4f} a_0 {a0:.4f}: excess energy {exc:.4f}, bound {(12+abs(mu))/(2*a0):.4f}, ratio {r:.3f}', flush=True)
c1 = 3.9-bond; c2 = .1-worst
print(f'control: 3.9 in the place of 4: margin {c1:+.3f} (must be negative); one tenth of the bound: margin {c2:+.3f} times the bound (must be negative)')
print(f'VALUE formula {err:.2e}\nVALUE bond {bond:.4f}\nVALUE cases {rows}\nVALUE ratio {worst:.4f}')
ok = err < 1e-9 and abs(bond-4) < 1e-9 and worst <= 1 and c1 < -.05 and c2 < -.05
print('RESULT', 'PASS' if ok else 'FAIL', f'seconds {time.time()-t0:.0f} MB {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=="darwin" else 1e3):.0f}'); sys.exit(not ok)
