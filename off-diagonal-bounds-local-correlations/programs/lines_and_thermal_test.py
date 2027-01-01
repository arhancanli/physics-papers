"""Third test of the paper "Off-diagonal correlations bound all local correlations".  Floating point.
Stability by another criterion than in the two other programs: F(r+s d), d > 0, r real, must have only real roots in s.
Negative association with random up-sets for ANY split of the bits; bonds in imaginary time; Theorem 2 with complex charged
operators (tau = 0); permanents; the log-generating bound in (G) AND (T); Heisenberg corollary in (G) AND (T).
usage: lines_and_thermal_test.py SEED SYSTEMS RATIO   (RATIO = V/t of a control; 0 = theorem range)"""
import sys, itertools as it, math, resource
import numpy as np
seed, ns, ratio = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]); rng = np.random.default_rng(seed)
R = {}
def rec(k, v, lim=1.):
    a = R.setdefault(k, [0, 0, -9.]); a[0] += 1; a[1] += v > lim+1e-6; a[2] = max(a[2], v)
def site(n, x, M):
    return np.kron(np.kron(np.eye(2**x), M), np.eye(2**(n-1-x)))
b1 = np.array([[0., 1.], [0., 0.]])
def prod(n, sites, Ms):
    A = np.eye(2**n)
    for x, M in zip(sites, Ms): A = A @ site(n, x, M)
    return A
def unit(i, j): M = np.zeros((2, 2)); M[i, j] = 1; return M
def model(n, heis=False):
    while True:
        E = [e for e in it.combinations(range(n), 2) if (not heis or (e[0] < n//2 <= e[1])) and rng.random() < (.6 if heis else .5)]
        A = np.eye(n)
        for x, y in E: A[x, y] = A[y, x] = 1
        if (np.linalg.matrix_power(A, n) > 0).all(): break
    b = [site(n, x, b1) for x in range(n)]; nn = [q.T@q for q in b]; H = np.zeros((2**n,)*2); u = np.zeros(n)
    for x, y in E:
        t = rng.exponential()+.05; V = ratio*t if ratio else 2*t*(1 if heis else rng.choice([1, -1, rng.uniform(-1, 1)], p=[.6, .1, .3]))
        H += -t*(b[x].T@b[y]+b[y].T@b[x]) + V*nn[x]@nn[y]; u[x] -= V/2; u[y] -= V/2
    if not heis: u = u*(1 if ratio or rng.random() < .5 else 0) + rng.normal(size=n)*rng.choice([0, .1] if ratio else [0, .5, 2])
    return H + sum(u[x]*nn[x] for x in range(n)), b, nn
class St:
    def __init__(s, H, nn, ground, N=None):
        s.g = ground; num = np.round(np.diag(sum(nn))).astype(int); s.e = np.zeros(len(H)); s.v = np.zeros_like(H)   # sector by sector: no rounding noise between sectors
        for M in range(len(nn)+1):
            j = np.where(num == M)[0]; s.e[j], s.v[np.ix_(j, j)] = np.linalg.eigh(H[np.ix_(j, j)])
        if ground:
            i = np.where(num == N)[0]; w, z = np.linalg.eigh(H[np.ix_(i, i)]); s.E = w[0]; s.f = np.zeros(len(H)); s.f[i] = abs(z[:, 0]); s.beta = 2.; s.gap1 = w[1]-w[0] if len(w) > 1 else None
        else: s.beta = float(rng.choice([.3, 1., 3., 8.])); s.E = s.e.min(); s.Z = np.exp(-s.beta*(s.e-s.E)).sum()
    def U(s, t): return (s.v*np.exp(-t*(s.e-s.E)))@s.v.T
    def table(s, X, Y, tau):
        if s.g: return np.array([s.f@x for x in X]) @ s.U(tau) @ np.array([y@s.f for y in Y]).T
        p, q = s.U(tau), s.U(s.beta-tau); return np.array([(q@x@p).ravel() for x in X]) @ np.array([y.T.ravel() for y in Y]).T / s.Z
    def corr(s, ops):
        ops = sorted(ops, key=lambda o: -o[0]); M = ops[0][1]
        for (t0, _), (t1, B) in zip(ops, ops[1:]): M = M@s.U(t0-t1)@B
        return s.f@M@s.f if s.g else np.trace(M@s.U(s.beta-ops[0][0]+ops[-1][0]))/s.Z
pat = list(it.product((0, 1), repeat=2)); lab = [(T, S) for T in pat for S in pat]
bits = np.array([list(T)+[1-c for c in S] for T, S in lab]); q = bits.sum(1)-2
def units(n, P): return [prod(n, P, [unit(S[i], T[i]) for i in range(2)]) for T, S in lab]
K = np.array([float(T != S and sum(T) == sum(S)) for T, S in lab]); D = np.array([float(T == S) for T, S in lab])
J = np.array([0. if k == 0 else (1. if T == (0, 1) else -1.) for k, (T, S) in zip(K, lab)])
b8 = np.array([list(x)+list(y) for x in bits for y in bits]); allb = np.array(list(it.product((0, 1), repeat=4)))
for r in range(ns):
    n = int(rng.integers(4, 7)); H, b, nn = model(n)
    for ground in (True, False):
        s = St(H, nn, ground, int(rng.integers(1, n)) if not ratio else n//2)
        for rep in range(5):
            tau = 0. if rep < 2 else float(rng.choice([.1, .5, 1.]))*s.beta
            z = [int(x) for x in rng.permutation(n)]; P = z[:2]; Q = z[2:4] if tau == 0 else [int(x) for x in rng.permutation(n)[:2]]
            m = s.table(units(n, P), units(n, Q), tau); sc = abs(m).max()
            Gm = np.array([[s.corr([(tau, b[x].T), (0., b[y])]) if tau else s.corr([(0., b[x].T@b[y])]) for y in Q] for x in P])
            Gp = np.array([[s.corr([(tau, b[x]), (0., b[y].T)]) if tau else s.corr([(0., b[x]@b[y].T)]) for y in Q] for x in P])
            S = math.sqrt(Gm.sum()*Gp.sum()); ga = math.sqrt(Gm.max()*Gp.max()); sg = (Gm.sum()/Gp.sum())**.5
            rec('coefficients >= 0', 1-m.min()/sc); ms = m*(sg**q)[:, None]; W = (ms*(q**2)[:, None]).sum(); Z = ms.sum()
            rec('W <= 2S+2S^2', W/(2*S+2*S*S)); rec('Z <= 4+2S+S^2/2', Z/(4+2*S+S*S/2))
            rec('bonds K, 6.2 S', abs(K@m@K-(K@m@D)*(D@m@K))/(6.2*S)); rec('bonds J, 6.2 S', abs(J@m@J)/(6.2*S)); rec('mean J = 0', 1+abs(J@m@D))
            p = (ms/Z).ravel()
            for _ in range(12):                                                # stability: real roots on lines
                x0 = rng.normal(size=8)*np.exp(rng.normal(size=8)); d = np.exp(rng.normal(size=8)*rng.choice([.3, 1.5])); nodes = np.cos(np.pi*(np.arange(5)+.5)/5)*3
                val = [p@np.prod(np.where(b8 == 1, x0+c*d, 1.), axis=1) for c in nodes]; ro = np.roots(np.polyfit(nodes, val, 4))
                rec('stability (Im/(1+|root|) < 1e-3)', 1+max(0, (abs(ro.imag)/(1+abs(ro))).max()-1e-3))
                pr = rng.permutation(8); A_, B_ = pr[:4], pr[4:]                 # up-sets of arbitrary halves of the bits
                fu = []
                for side in (A_, B_):
                    gen = allb[rng.integers(0, 16, size=rng.integers(1, 4))]; fu.append(np.array([(b8[:, side] >= g).all(1) for g in gen]).any(0).astype(float))
                rec('negative association', 1+(p@(fu[0]*fu[1])-(p@fu[0])*(p@fu[1])))
            if tau == 0:                                                         # Theorem 2, complex, charged
                X, Y = (rng.normal(size=(4, 4))+1j*rng.normal(size=(4, 4)) for _ in '12'); ix = {t: i for i, t in enumerate(pat)}
                xv, yv = (np.array([M[ix[S_], ix[T]] for T, S_ in lab]) for M in (X, Y))
                rec('Theorem 2 complex charged', abs(xv@m@yv-(xv@m@D)*(D@m@yv))/(32*6**4*4*8*np.linalg.norm(X, 2)*np.linalg.norm(Y, 2)*ga))
        for k in (2, 3):
            grid = [(c*s.beta, x) for c in (0., .3, .8) for x in range(n)]; pt = [grid[i] for i in rng.permutation(len(grid))[:2*k]]
            G = np.array([[s.corr([(a[0], b[a[1]].T), (c[0], b[c[1]])]) for c in pt[k:]] for a in pt[:k]]); gk = s.corr([(a[0], b[a[1]].T) for a in pt[:k]]+[(c[0], b[c[1]]) for c in pt[k:]])
            pp = [np.prod([G[i, w[i]] for i in range(k)]) for w in it.permutations(range(k))]
            rec(f'permanent bound n={k}', gk/((k**k/math.factorial(k))**2*sum(pp))); rec(f'max bound n={k}', gk/(k**(2*k)/math.factorial(k)*max(pp)))
        occ = np.array([np.diag(x) for x in nn]); pr = s.f**2 if ground else np.einsum('ij,ij->i', s.v*np.exp(-s.beta*(s.e-s.E)), s.v)/s.Z
        for _ in range(4):
            z = rng.permutation(n); al, be = np.zeros(n), np.zeros(n); al[z[:2]] = rng.normal(size=2)*.5; be[z[2:4]] = rng.normal(size=2)*.5; lg = lambda h: math.log(pr@np.exp(h@occ))
            G0 = np.array([[s.corr([(0., b[x].T@b[y])]) if x != y else 0 for y in range(n)] for x in range(n)])
            rec('log bound '+('G' if ground else 'T'), abs(lg(al+be)-lg(al)-lg(be))/(.5*math.exp(abs(al).sum()+abs(be).sum())*(abs(al)@G0@abs(be))))
    n = 6; H, b, nn = model(n, True)                                             # Heisenberg, rotated: S.S = -(b*b+h.c.)/2+(n-1/2)(n-1/2)
    for ground in (True, False):
        s = St(H, nn, ground, 3); I = np.eye(2**n); sg = lambda x, y: -1. if (x < 3) != (y < 3) else 1.
        SS = {(x, y): sg(x, y)*(b[x].T@b[y]+b[y].T@b[x])/2+(nn[x]-I/2)@(nn[y]-I/2) for x, y in it.combinations(range(n), 2)}; c2 = {k: s.corr([(0., M)]) for k, M in SS.items()}
        for p_, q_ in it.combinations(SS, 2):
            if set(p_) & set(q_): continue
            rec('Heisenberg 4.2, '+('G' if ground else 'T'), abs(s.corr([(0., SS[p_]@SS[q_])])-c2[p_]*c2[q_])/(4.2*sum(abs(c2[tuple(sorted((i, j)))]) for i in p_ for j in q_)))
print(f'seed {seed}, {ns} systems, V/t = {ratio if ratio else "in [-2,2]"}: name | tests | above 1 | largest value/bound')
for k, (a, c, d) in R.items(): print(f'  {k:38s} {a:6d} {c:5d} {d:10.4g}')
if not ratio: print('PASS' if not any(v[1] for v in R.values()) else 'VIOLATION')
print('  peak MB', round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))
sys.exit(1 if not ratio and any(v[1] for v in R.values()) else 0)
