"""Tests of the inequalities of the paper "Off-diagonal correlations bound all local correlations".
Random hard-core boson systems with 5 to 7 sites, full space of 2^n states.  No eigenvalue solver:
ground state by repeated squaring of c-H in the sector of N particles, exp(-s H) by Taylor series
of s(c-H) and squaring (all matrix elements >= 0).  Operators by bit patterns.
Usage: python local_patterns_test.py SEED NUMBER_OF_SYSTEMS [V/2t for a control]
Floating point."""
import sys, itertools, math, resource
import numpy as np
seed, nsys = int(sys.argv[1]), int(sys.argv[2])
ctrl = float(sys.argv[3]) if len(sys.argv) > 3 else None
rng = np.random.default_rng(seed)

def embed(O, sites, n):
    "operator O (2^a x 2^a, bit i of the index = sites[i]) on the full space"
    a, dim = len(sites), 2**n
    M = np.zeros((dim, dim))
    st = np.arange(dim)
    loc = sum((((st >> s) & 1) << i) for i, s in enumerate(sites))
    rest = st & ~sum(1 << s for s in sites)
    put = np.array([sum(1 << sites[i] for i in range(a) if (k >> i) & 1) for k in range(2**a)])
    for k in range(2**a):
        M[rest | put[k], st] += O[k, loc]
    return M

pop = lambda k: bin(k).count("1")
BD = np.array([[0., 0.], [1., 0.]]); BB = BD.T            # b*, b in the basis (empty, occupied)

def system():
    n = int(rng.integers(5, 8))
    edges = {tuple(sorted((i, int(rng.integers(0, i))))) for i in range(1, n)}
    for e in itertools.combinations(range(n), 2):
        if rng.random() < .35: edges.add(e)
    H = np.zeros((2**n, 2**n)); st = np.arange(2**n)
    kind = rng.integers(0, 3)
    for x, y in edges:
        t = rng.uniform(.2, 1.)
        D = ctrl if ctrl else (1. if kind == 0 else rng.choice([-1., 1.]) if kind == 1 else rng.uniform(-1, 1))
        H -= t * (embed(np.kron(BD, BB), (y, x), n) + embed(np.kron(BB, BD), (y, x), n))
        H += np.diag(2*D*t * ((st >> x) & 1) * ((st >> y) & 1))
    u = rng.uniform(-1, 1, n) * rng.choice([0., 1., 3.])
    if ctrl or rng.random() < .3:                            # symmetric point of the density
        u = u*.3 - np.array([sum(.5*H_V(H, x, y) for y in range(n) if y != x) for x in range(n)])
    H += np.diag(sum(u[x] * ((st >> x) & 1) for x in range(n)))
    return n, H

def H_V(H, x, y):
    "interaction read off from the matrix"
    a, b = 1 << x, 1 << y
    return H[a | b, a | b] - H[a, a] - H[b, b] + H[0, 0]

def expm(H, s):
    c = np.abs(H).sum(0).max(); B = s * (c*np.eye(len(H)) - H)
    k = max(0, int(np.ceil(np.log2(max(np.abs(B).sum(0).max(), 1e-300))))+1); B = B / 2**k
    E = T = np.eye(len(H))
    for j in range(1, 24): T = T @ B / j; E = E + T
    lc = s*c / 2**k; E = E * np.exp(-lc)
    for _ in range(k): E = E @ E
    return E

def ground(H, n, N):
    idx = np.array([k for k in range(2**n) if pop(k) == N]); h = H[np.ix_(idx, idx)]
    B = np.abs(h).sum(0).max()*np.eye(len(idx)) - h
    for _ in range(70): B = B @ B; B /= B.max()
    v = B.sum(1); v /= np.linalg.norm(v); f = np.zeros(2**n); f[idx] = v
    return f, float(v @ h @ v), float(np.linalg.norm(h @ v - (v @ h @ v)*v))

class State:
    def __init__(s, n, H, kind):
        s.n, s.kind = n, kind
        if kind == "G":
            s.N = int(rng.integers(1, n)); s.f, E, s.res = ground(H, n, s.N); s.H = H - E*np.eye(len(H))
        else:
            s.beta = float(rng.choice([.3, 1., 3.])); s.H = H; s.res = 0.
            s.Z = np.trace(expm(H, s.beta))
        s.cache = {}
    def U(s, t):
        t = round(t, 9)
        if t not in s.cache: s.cache[t] = expm(s.H, t)
        return s.cache[t]
    def av(s, ops):
        "ops = [(time, matrix)], times not increasing"
        if s.kind == "G":
            v = s.f
            for i in range(len(ops)-1, -1, -1):
                v = ops[i][1] @ v
                if i: v = s.U(ops[i-1][0]-ops[i][0]) @ v
            return float(s.f @ v)
        M = ops[0][1]
        for i in range(1, len(ops)): M = M @ s.U(ops[i-1][0]-ops[i][0]) @ ops[i][1]
        return float(np.einsum("ij,ji->", M, s.U(s.beta - ops[0][0] + ops[-1][0]))) / s.Z

def charge_part(a, k):
    "sum of the matrix units |S><T| with |T|-|S| = k"
    return np.array([[float(pop(T)-pop(S) == k) for T in range(2**a)] for S in range(2**a)])

worst = dict(lemmaD=0., bonds=0., currents=0., rayleigh=0., lemmaC=0., four_lo=0., four_hi=0., n3=0., perm2=0., perm3=0., prop4=0., theorem2=0.)
bad = dict.fromkeys(worst, 0); cnt = dict.fromkeys(worst, 0); resid = 0.; biggestS = 0.
def rec(key, r, tol=1e-7):
    cnt[key] += 1; worst[key] = max(worst[key], r)
    if r > 1 + tol: bad[key] += 1

def perm(G): return sum(np.prod([G[i, p[i]] for i in range(len(G))]) for p in itertools.permutations(range(len(G))))
def best(G): return max(np.prod([G[i, p[i]] for i in range(len(G))]) for p in itertools.permutations(range(len(G))))

for it in range(nsys):
    n, H = system()
    for kind in "GT":
        S0 = State(n, H, kind); resid = max(resid, S0.res)
        tmax = S0.beta if kind == "T" else 2.
        for rep in range(6):
            tau = 0. if rep % 2 == 0 else float(rng.uniform(0, tmax))
            a, b = (2, 2) if rep < 4 else ((2, 3) if n > 5 or tau else (2, 2))
            if tau == 0: s = rng.permutation(n)[:a+b]; P, Q = tuple(map(int, s[:a])), tuple(map(int, s[a:]))
            else: P, Q = (tuple(map(int, rng.permutation(n)[:c])) for c in (a, b))
            lo = np.array([[S0.av([(tau, embed(BD, (x,), n)), (0., embed(BB, (y,), n))]) for y in Q] for x in P])
            hi = np.array([[S0.av([(tau, embed(BB, (x,), n)), (0., embed(BD, (y,), n))]) for y in Q] for x in P])
            S = math.sqrt(lo.sum()*hi.sum()); g = math.sqrt(lo.max()*hi.max()); biggestS = max(biggestS, S)
            w = {k: S0.av([(tau, embed(charge_part(a, k), P, n)), (0., embed(charge_part(b, -k), Q, n))]) for k in range(-min(a, b), min(a, b)+1)}
            def bound():
                v = []
                for r in np.exp(np.linspace(-3, 3, 61)) * math.sqrt(lo.sum()/hi.sum()):
                    W = sum(k*k*r**k*w[k] for k in w); Z = sum(r**k*w[k] for k in w); v.append(W + Z*W*W)
                return min(v)
            bd = bound(); one = np.eye(2**n)
            def cov(X, Y): return S0.av([(tau, X), (0., Y)]) - S0.av([(tau, X), (0., one)])*S0.av([(tau, one), (0., Y)])
            for _ in range(3):
                OP, OQ = (rng.normal(size=(2**c, 2**c))*charge_part(c, 0)*(rng.random((2**c, 2**c)) < .5) for c in (a, b))
                XP, XQ = embed(OP, P, n), embed(OQ, Q, n)
                mP, mQ = S0.av([(0., XP)]), S0.av([(0., XQ)])
                lP, lQ = np.abs(OP - mP*np.eye(2**a)).max(), np.abs(OQ - mQ*np.eye(2**b)).max()
                if min(lP, lQ) < 1e-6: continue
                c = abs(cov(XP, XQ)); rec("lemmaD", c/(lP*lQ*bd))
                m = (a+b)//2; C = 4*(2+2**(a+b))*min(a, b)**2*3**(a+b)*m**(2*m)/math.factorial(m)
                rec("theorem2", c/(C*np.linalg.norm(OP, 2)*np.linalg.norm(OQ, 2)*g))
            if a == b == 2:
                K = np.kron(BD, BB) + np.kron(BB, BD); J = np.kron(BD, BB) - np.kron(BB, BD)
                rec("bonds", abs(cov(embed(K, P, n), embed(K, Q, n)))/(6.2*S))
                rec("currents", abs(cov(embed(J, P, n), embed(J, Q, n)))/(6.2*S))
                # the whole table m(T,S;T',S') and Lemma C for random functions, half of them monotone
                m = np.array([[S0.av([(tau, embed(np.outer(np.eye(4)[s1], np.eye(4)[t1]), P, n)), (0., embed(np.outer(np.eye(4)[s2], np.eye(4)[t2]), Q, n))])
                      for s2 in range(4) for t2 in range(4)] for s1 in range(4) for t1 in range(4)])
                q1 = np.array([pop(t1)-pop(s1) for s1 in range(4) for t1 in range(4)]); mu = m/m.sum()
                var = (mu.sum(1)*q1**2).sum() - (mu.sum(1)*q1).sum()**2
                flips = [(i, j) for i in range(16) for j in range(i) if pop(i ^ j) == 1]
                for tr in range(20):
                    ph, ps = rng.normal(size=16), rng.normal(size=16)
                    if tr % 2: ph, ps = (np.array([sum(z[k] for k in range(16) if k & i == k) for i in range(16)]) for z in (rng.exponential(size=16)*(rng.random(16) < .3)+1e-3, rng.exponential(size=16)*(rng.random(16) < .3)+1e-3))
                    L1, L2 = (max(abs(z[i]-z[j]) for i, j in flips) for z in (ph, ps))
                    # index = (S,T) bits; omega bit = 1 - S bit: one flip stays one flip
                    c = (mu*np.outer(ph, ps)).sum() - (mu.sum(1)@ph)*(mu.sum(0)@ps); rec("lemmaC", abs(c)/(L1*L2*var))
            # Lemma B: F multi-affine is stable exactly if F_i F_j - F F_ij >= 0 at all real points (Branden)
            def JJ(z, o, sites):
                M = np.ones((1, 1))
                for i in range(len(sites)): M = np.kron(np.array([[o[i], z[i]*o[i]], [1., z[i]]]), M)
                return embed(M, sites, n)
            for tr in range(6):
                x = rng.normal(size=2*(a+b)) * np.exp(rng.normal(size=2*(a+b))); i, j = rng.permutation(2*(a+b))[:2]; v = {}
                for e1 in (0., 1.):
                    for e2 in (0., 1.):
                        x[i], x[j] = e1, e2
                        v[e1, e2] = S0.av([(tau, JJ(x[:a], x[a:2*a], P)), (0., JJ(x[2*a:2*a+b], x[2*a+b:], Q))])
                A = v[0, 0]; B1 = v[1, 0]-A; B2 = v[0, 1]-A; DD = v[1, 1]-v[1, 0]-v[0, 1]+A
                sc = abs(B1*B2)+abs(A*DD)+1e-9*max(map(abs, v.values()))**2
                rec("rayleigh", 1 - (B1*B2-A*DD)/sc)
        # Theorem 3: distinct space-time points
        for nn in (2, 2, 3):
            pts = set()
            while len(pts) < 2*nn: pts.add((round(float(rng.choice([0., .25, .5, 1.]))*tmax*.9, 6), int(rng.integers(n))))
            pts = [list(pts)[i] for i in rng.permutation(2*nn)]; p, q = pts[:nn], pts[nn:]
            def corr(ps_, qs_):
                ops = [(t, embed(BD, (x,), n)) for t, x in ps_] + [(t, embed(BB, (x,), n)) for t, x in qs_]
                return S0.av(sorted(ops, key=lambda o: -o[0]))
            G = np.array([[corr([pi], [qj]) for qj in q] for pi in p]); gn = corr(p, q)
            if nn == 2:
                A, B = math.sqrt(G[0, 0]*G[1, 1]), math.sqrt(G[0, 1]*G[1, 0]); sc = (A+B)**2
                if sc < 1e-10: continue
                rec("four_hi", gn/sc); rec("four_lo", 1 + ((A-B)**2 - gn)/sc); rec("perm2", gn/(4*perm(G)))
            elif best(G) > 1e-10: rec("n3", gn/(121.5*best(G))); rec("perm3", gn/((27/6)**2*perm(G)))
        # Proposition 4 (ground state, equal time)
        if kind == "G":
            st = np.arange(2**n); s = rng.permutation(n); al = np.zeros(n); be = np.zeros(n)
            al[s[:2]] = rng.normal(size=2); be[s[2:5]] = rng.normal(size=3)
            occ = np.array([(st >> x) & 1 for x in range(n)]); pr = S0.f**2
            lg = lambda h: math.log(float(pr @ np.exp(h @ occ)))
            G = np.array([[S0.av([(0., embed(BD, (x,), n) @ embed(BB, (y,), n))]) if x != y else 0. for y in range(n)] for x in range(n)])
            rec("prop4", abs(lg(al+be)-lg(al)-lg(be))/(.5*math.exp(np.abs(al).sum()+np.abs(be).sum())*(np.abs(al)@G@np.abs(be))))
print(f"seed {seed}, {nsys} systems, V/2t = {'in [-1,1]' if ctrl is None else ctrl}: value / bound (a theorem is violated if > 1)")
for k in worst: print(f"  {k:9s} largest {worst[k]:12.6g}   above 1: {bad[k]:5d} of {cnt[k]}")
print(f"  largest |cov(K,K')|/S = {6.2*worst['bonds']:.4f}, |cov(J,J')|/S = {6.2*worst['currents']:.4f}; residual of ground states {resid:.1e}; largest S {biggestS:.2f}")
print("  peak memory MB", round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))
if ctrl is None: print("PASS" if not any(bad.values()) else "VIOLATION"); sys.exit(1 if any(bad.values()) else 0)
