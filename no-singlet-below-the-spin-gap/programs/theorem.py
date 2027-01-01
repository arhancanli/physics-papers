# Floating-point tests of Theorem 1 and Corollary 1 on random small systems with mixed spins. usage: theorem.py [CASES] [SEED]
import sys, resource, numpy as np
n_cases = int(sys.argv[1]) if len(sys.argv) > 1 else 600
g = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
def spin(s):
    m = np.arange(s, -s-1, -1); up = np.diag(np.sqrt(s*(s+1)-m[1:]*(m[1:]+1)), 1)
    return np.diag(m), up
def build(S, J, Z, D, h):
    d = [int(2*s+1) for s in S]; n = len(S)
    def at(x, o): return np.kron(np.kron(np.eye(int(np.prod(d[:x]))), o), np.eye(int(np.prod(d[x+1:]))))
    z = [at(x, spin(S[x])[0]) for x in range(n)]; u = [at(x, spin(S[x])[1]) for x in range(n)]
    H = sum(D[x]*z[x]@z[x] - h[x]*z[x] for x in range(n))
    for x in range(n):
        for y in range(x): H = H + .5*J[x, y]*(u[x]@u[y].T + u[x].T@u[y]) + Z[x, y]*z[x]@z[y]
    return H, np.diag(sum(z))
def levels(H, m): return {M: np.linalg.eigvalsh(H[np.ix_(m == M, m == M)]) for M in np.unique(m)}
def graph(n):
    while True:
        A = np.tril(g.random((n, n)) < .7, -1); R = np.eye(n, dtype=bool) | A | A.T
        if np.linalg.matrix_power(R.astype(int), n).min() > 0: return A
def case(kind, lam=1., half=False):
    n = int(g.integers(2, 5)) if not half else int(g.integers(2, 7)); S = [.5]*n if half else [float(s) for s in g.choice([.5, 1, 1.5], n)]
    A = graph(n); e = g.choice([-1, 1], n); a = np.exp(g.normal(0, 1.3, (n, n)))*A
    J = -a*np.outer(e, e) if kind != 'frustrated' else a
    Z = a*lam*(g.uniform(-1, 1, (n, n)) if g.random() < .5 else g.choice([-1, 1], (n, n)))
    if kind == 'frustrated': Z = a
    if kind == 'easy': Z = 3*a*g.choice([-1, 1], (n, n))
    D = np.exp(g.normal(0, 1, n))*(g.random(n) < .5); D = -3*D if kind == 'negD' else D
    if kind == 'frustrated': D = 0*D
    h = np.zeros(n) if kind == 'frustrated' else g.normal(0, 1, n)*(g.random() < .6)
    H, m = build(S, J, Z, D, h); return levels(H, m), max(1, abs(H).max())
def test(L, sc, c=.5):     # worst value of [E1 - E - c*Delta]/scale and of the convexity
    w1 = w2 = 9.; r = 0.
    for M in L:
        if M-1 in L and M+1 in L and len(L[M]) > 1:
            dl = L[M+1][0]+L[M-1][0]-2*L[M][0]; gp = L[M][1]-L[M][0]; w1 = min(w1, (gp-c*dl)/sc); w2 = min(w2, dl/sc)
            if gp > 1e-6*sc: r = max(r, c*dl/gp)
    return w1, w2, r
bad = 0
W = np.array([test(*case('ok')) for _ in range(n_cases)]); bad += (W[:, :2].min() < -1e-9)
print(f"Theorem 1, {n_cases} random cases, spins 1/2, 1, 3/2 mixed, D >= 0, fields: worst margin {W[:,0].min():.1e} (gap), {W[:,1].min():.1e} (convexity); largest ratio {W[:,2].max():.6f}: {'FAILED' if bad else 'ok'}")
for k, t in (('negD', 'D < 0'), ('easy', '|Z| = 3|J|'), ('frustrated', 'frustrated signs')):
    c = [test(*case(k)) for _ in range(n_cases)]; v = sum(x[0] < -1e-9 or x[1] < -1e-9 for x in c); bad += v == 0
    print(f"control that must fail, {t}: {v} of {n_cases} cases violate the inequalities: {'ok' if v else 'CONTROL DID NOT FAIL'}")
for lam in (0, .25, .5, .75):
    r = max(test(*case('ok', lam, True), c=1/(1+lam))[2] for _ in range(n_cases)); print(f"open question, spin 1/2, |Z| <= {lam}|J|: largest [E(M+1)+E(M-1)-2E(M)]/((1+l)(E1-E)) = {r:.6f}")
def heis(n, B, s=.5):
    J = np.zeros((n, n))
    for a, b, j in B: J[max(a, b), min(a, b)] = j
    H, m = build([s]*n, J, J, np.zeros(n), np.zeros(n)); return levels(H, m)
def mult(L):       # energies of the multiplets of each total spin: levels of the sector S without those of the sector S+1
    o = {}
    for M in sorted(M for M in L if M >= 0):
        e = list(L[M])
        for x in L.get(M+1, []): e.pop(int(np.argmin(abs(np.array(e)-x))))
        o[M] = np.sort(e)
    return o
def rule(m, S):    # margin in (I) for S = 0 and in (II) for S >= 1/2; None if one of the two levels does not exist
    if S+1 not in m or len(m[S]) < 2: return None
    return m[S][1]-m[S][0] - (1. if S == 0 else .5)*(m[S+1][0]-m[S][0])
cl = {'0': [], '1/2': [], '>= 1': []}; wrong = 0
for _ in range(n_cases):
    n = int(g.integers(2, 5)); s = [float(x) for x in g.choice([.5, 1, 1.5], n)]; e = g.choice([-1, 1], n)
    if g.random() < .3: n = 4; s = [float(g.choice([.5, 1, 1.5]))]*2; s += s; e = np.array([1, -1, 1, -1])
    J = -np.exp(g.normal(0, 1.3, (n, n)))*graph(n)*np.outer(e, e)
    m = mult(levels(*build(s, J, J, np.zeros(n), np.zeros(n)))); S = abs(float(e @ np.array(s))); E0 = min(v[0] for v in m.values() if len(v))
    wrong += abs(m[S][0]-E0) > 1e-9*max(1, abs(E0)); r = rule(m, S)
    if r is not None: cl['0' if S == 0 else '1/2' if S == .5 else '>= 1'].append(r/max(1, abs(E0)))
b = wrong > 0 or any(not v or min(v) < -1e-9 for v in cl.values()); bad += b
print(f"(I) and (II), {n_cases} random unfrustrated Heisenberg clusters: ground state has spin |S_A - S_B| in all but {wrong}; worst margins " + ', '.join(f"S {k}: {min(v):.1e} ({len(v)} cases)" for k, v in cl.items()) + f": {'FAILED' if b else 'ok'}")
for n in (6, 8):
    m = mult(heis(n, [(i, (i+1) % n, -1) for i in range(n)])); a, t = m[0][0]-m[n/2][0], m[1][0]-m[n/2][0]; bad += a >= t
    print(f"control that must fail, (I) without the condition S = 0: ferromagnetic ring of {n}: lowest singlet {a:.4f}, lowest triplet {t:.4f}: {'ok' if a < t else 'CONTROL DID NOT FAIL'}")
def cu3(Dz):   # exchange constants (kelvin) fitted by Iida, Qiu and Sato, arXiv:1005.3975, eq. (6); ratio second doublet / lowest level that is mostly S = 3/2
    sp1 = [np.array([[0, 1], [1, 0]])/2, np.array([[0, -1j], [1j, 0]])/2, np.diag([.5, -.5])]
    s = [[np.kron(np.kron(np.eye(2**x), o), np.eye(2**(2-x))) for o in sp1] for x in range(3)]; H = 0
    for x, y, a, b in ((0, 1, 4.19, 4.67), (1, 2, 4.14, 4.42), (2, 0, 4.14, 4.42)):
        H = H + a*(s[x][0]@s[y][0]+s[x][1]@s[y][1]) + b*s[x][2]@s[y][2] + Dz*(s[x][0]@s[y][1]-s[x][1]@s[y][0])
    e = np.linalg.eigvalsh(H)*.0861733; return e-e[0]
for t, a in (('with the z part of', .66), ('without', 0.)):
    e = cu3(a); print(f"Cu3, fitted constants {t} the Dzyaloshinskii-Moriya term: levels {e[2]:.3f}, {e[4]:.3f}, {e[7]:.3f} meV, second doublet / highest level = {e[2]/e[7]:.3f}")
for jp in (0, .2, .25, .3, .5, .9):
    L = heis(3, [(0, 1, 1), (1, 2, 1), (0, 2, jp)]); q = (L[.5][1]-L[.5][0])/(L[1.5][0]-L[.5][0]); bad += abs(q-2/3*(1-jp)) > 1e-9
    print(f"three spins 1/2, J = 1, 1, {jp}: second doublet / quartet = {q:.4f}", end='; ' if jp < .9 else '\n')
for n in (3, 5, 7, 9):
    L = heis(n, [(i, i+1, 1) for i in range(n-1)]); print(f"open chain of {n}: {(L[.5][1]-L[.5][0])/(L[1.5][0]-L[.5][0]):.4f}", end='; ' if n < 9 else '\n')
for n in (4, 6, 8):
    L = heis(n, [(i, (i+1) % n, 1) for i in range(n)]); d = L[1][0]-L[0][0]; bad += d > np.pi**2/n; print(f"ring of {n}: spin gap {d:.4f} <= pi^2/n = {np.pi**2/n:.4f}", end='; ' if n < 8 else '\n')
print(f"peak {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>(20 if sys.platform == 'darwin' else 10)} MB; {'FAILED' if bad else 'ALL CHECKS PASSED'}"); sys.exit(bool(bad))
