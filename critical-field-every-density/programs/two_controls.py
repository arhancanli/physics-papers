"""Set two, program 3 (written separately from set one; uses the functions of two_comparison.py). Floating point, no part of a proof.
(1) Theorem 2.1 with other factors in the place of m^2/2, A = 0 and without eps. Controls without random starts: 1.5 and 3 must fail for the
    product states with v_x = (n(1-n))^(1/2) exp(i t_x), t_x = pi (parity) on the cube, 4 pi x/5 on C5, 2 pi (x_1+x_2)/3 on the 3x3 torus,
    and the density n that makes the violation of a product state largest (a formula).  A search with random starts finds no violation at m^2/2, 1/2 and 1.
(2) Walls: order forced to vanish on one row of the 4x3 torus; the gradient that the reference copy sees, against the excess energy.
(3) Lemma 6.2: least eigenvalue of curl* curl on fields orthogonal to gradients, times n^2/4, on five boxes.
(4) The covering (9.1) for boxes with sides that are not powers of two."""
import itertools, os, resource, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, scipy.sparse as sp
from two_comparison import Model, D, cube, low, margin, torus
rng = np.random.default_rng(11); t0 = time.time(); fail15 = []; fail3 = []; small = []; at1 = []
for name, V, B in (('cube', 8, cube), ('C5', 5, [(i, (i+1) % 5) for i in range(5)]), ('3x3', 9, torus(3, 3))):
    M = Model(V, B); z = 2*len(B)/V; th = {'cube': [np.pi*bin(x).count('1') for x in range(8)], 'C5': [.8*np.pi*x for x in range(5)], '3x3': [2*np.pi*(x//3+x % 3)/3 for x in range(9)]}[name]; ph = np.exp(1j*np.array(th)); O = np.zeros(len(B))
    def fixed(mu, lam, E0):
        n = min(1, .5+mu*V/(2*(lam*(abs(D(B, O, ph))**2).sum()+2*sum((ph[x].conj()*ph[y]).real for x, y in B)))); w = np.ones(1)
        for a in ph: w = np.kron(w, np.array([np.sqrt(1-n), np.sqrt(n)*a]))
        v = np.array([np.vdot(w, s@w) for s in M.S]); assert abs(np.vdot(w, w)-1) < 1e-12 and abs(v-np.sqrt(n*(1-n))*ph).max() < 1e-12
        return np.vdot(w, M.H(mu, O)@w).real-E0-lam*(abs(D(B, O, v))**2).sum()
    for mu in (0, .6*z):
        E0, N, a0, m, eps = M.ref(mu); r = [margin(M, mu, np.zeros(len(B)), E0, lam, 0, 3, 25, rng) for lam in (m*m/2, .5, 1)]; r += [fixed(mu, 1.5, E0), fixed(mu, 3, E0)]; small += r[:2]; at1.append(r[2]); fail15.append(r[3]); fail3.append(r[4])
        print(f'(1) {name:4s} mu={mu:.1f} m^2/2={m*m/2:.4f}: factor m^2/2 {r[0]:+.4f}, 0.5 {r[1]:+.4f}, 1 {r[2]:+.4f}, 1.5 {r[3]:+.4f}, 3 {r[4]:+.4f}', flush=True)
V, B = 12, torus(4, 3); M = Model(V, B); H0 = M.H(0, np.zeros(len(B))).real.tocsr(); e0 = low(H0)[0]; m = M.ref(0)[3]; walls = True
for occ in ('empty', 'full', 'mixed'):
    pen = sum((M.n[x] if occ == 'empty' or (occ == 'mixed' and x % 2) else sp.identity(2**V)-M.n[x]) for x in range(3)); w = low((H0+200*pen).tocsr())[1]
    ex = w@(H0@w)-e0; P = sum(M.S[x] for x in (6, 7, 8))/3; P = P+P.T; Pw = P@w; psi = np.array([(Pw@(s@w)+w@(s@Pw))/2 for s in M.S]); g = (np.abs(D(B, np.zeros(len(B)), psi))**2).sum()/(Pw@Pw+1)*m*m/2; walls &= 0 < g < ex
    print(f'(2) row 0 {occ:5s}: excess {ex:.3f}; two-point function with row 2, on rows 0 to 3: {psi[0]:.3f} {psi[3]:.3f} {psi[6]:.3f} {psi[9]:.3f}; bound from its gradient {g:.5f}', flush=True)
def hodge(n):
    pts = list(itertools.product(*map(range, n))); s = {p: i for i, p in enumerate(pts)}; e = {}; up = lambda p, k: tuple(p[i]+(i == k) for i in range(3))
    for p in pts:
        for k in range(3):
            if p[k]+1 < n[k]: e[(p, k)] = len(e)
    d0 = np.zeros((len(e), len(pts))); F = []
    for (p, k), i in e.items(): d0[i, s[p]] = -1; d0[i, s[up(p, k)]] = 1
    for p in pts:
        for k in range(3):
            for l in range(k+1, 3):
                if p[k]+1 < n[k] and p[l]+1 < n[l]: r = np.zeros(len(e)); r[e[(p, k)]] += 1; r[e[(up(p, k), l)]] += 1; r[e[(up(p, l), k)]] -= 1; r[e[(p, l)]] -= 1; F.append(r)
    F = np.array(F); assert abs(F@d0).max() < 1e-12; w = np.linalg.eigvalsh(F.T@F); k = (w < 1e-9).sum(); assert k == len(pts)-1; return w[k]*max(n)**2/4
h = [hodge(n) for n in ((2, 2, 2), (3, 4, 4), (4, 5, 5), (5, 5, 6), (6, 6, 6))]; print('(3) must be at least 1:', ' '.join(f'{x:.3f}' for x in h))
def split(n, j):
    iv = [(0, n)]
    for _ in range(j): iv = [t for a, b in iv for t in ((a, (a+b)//2), ((a+b)//2, b))]
    return iv
mx = 0
for t in range(60):
    L = int(rng.integers(9, 34)); J = int(np.log2(L/2)); W = rng.random((L,)*3)**rng.choice([1, 8, 60])*rng.choice([.01, .3, 6]); K = 10**rng.uniform(-1, 1.5); sel = []; has = {}
    for j in range(J, 0, -1):
        iv = split(L, j)
        for q in itertools.product(range(2**j), repeat=3):
            w = W[tuple(slice(*iv[i]) for i in q)].sum(); below = j < J and any(has[(j+1,)+tuple(2*a+b for a, b in zip(q, c))] for c in itertools.product((0, 1), repeat=3)); inF = w >= K*(2**j/L)**3; has[(j,)+q] = below or inF
            if inF and not below: sel.append(w)
    mx = max(mx, W.sum()/(9*sum(sel)+64*K/L**3))
print(f'(4) covering, 60 weights: largest left side / right side {mx:.3f}')
print(f'VALUE factor_small {min(small):.2e}\nVALUE factor_one {min(at1):.2e}\nVALUE control_15 {max(fail15):.4f}\nVALUE control_3 {max(fail3):.4f}\nVALUE hodge {min(h):.4f}\nVALUE covering {mx:.4f}')
ok = min(small) > -1e-6 and max(fail15) < -1 and max(fail3) < -1 and walls and min(h) >= 1 and mx <= 1
print('RESULT', 'PASS' if ok else 'FAIL', f'seconds {time.time()-t0:.0f} MB {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=="darwin" else 1e3):.0f}'); sys.exit(not ok)
