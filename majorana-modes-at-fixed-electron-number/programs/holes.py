"""holes.py: the moving holes: cost of half fluxes, weight of the line, lowest levels at a momentum, parity effect without tubes, and a small many-body test
of weak coupling between the unpaired electrons and a gas of holes.  Floating point, small systems; no part of a proof.  Needs numpy and scipy."""
import functools, itertools, resource, sys
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
rng = np.random.default_rng(11); bad = []
print = functools.partial(print, flush=True)
peak = lambda: resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform == 'darwin' else 2**10)
def check(name, value, limit, above=False):
    ok = (value > limit) if above else (value < limit)
    if not ok: bad.append(name)
    print(f"  {'ok  ' if ok else 'BAD '} {name}: {value:.3g} ({'must be above' if above else 'must be below'} {limit:g})")
def lowest(H, k=1):
    if H.shape[0] < 400: e, U = np.linalg.eigh(H.toarray()); return e[:k], U[:, :k]
    e, U = sl.eigsh(H, k=k, which='SA', tol=1e-10, v0=np.ones(H.shape[0]), ncv=max(24, 2*k+8)); o = np.argsort(e); return e[o], U[:, o]
class Gas:
    """N hard-core bosons on an L x L torus with m orbitals at each site; A[x,y,d] = phase of the bond from (x,y) in direction d"""
    def __init__(self, L, m, N):
        self.L, self.m, self.N, self.M = L, m, N, L*L*m
        self.c = np.array([sum(1 << i for i in C) for C in itertools.combinations(range(self.M), N)], dtype=np.int64); self.c.sort(); rows, cols, lab = [], [], []
        self.site = lambda x, y, i: ((x % L)*L+y % L)*m+i
        for x, y, d in itertools.product(range(L), range(L), (0, 1)):
            for i, j in itertools.product(range(m), repeat=2):
                a, b = self.site(x, y, i), self.site(x+(d == 0), y+(d == 1), j); k = np.nonzero((self.c >> a & 1) & ~(self.c >> b) & 1)[0]
                rows.append(np.searchsorted(self.c, self.c[k] ^ (1 << a) ^ (1 << b))); cols.append(k); lab.append(np.full(len(k), (x*L+y)*2+d))
        self.r, self.k, self.l = (np.concatenate(z) for z in (rows, cols, lab))
    def H(self, A=None):
        z = -np.ones(len(self.l)) if A is None else -np.exp(1j*A.ravel()[self.l]); X = sp.csr_matrix((z, (self.r, self.k)), shape=(len(self.c),)*2); return X+X.conj().T
def faceflux(A): return A[:, :, 0]+np.roll(A[:, :, 1], -1, 0)-np.roll(A[:, :, 0], -1, 1)-A[:, :, 1]

print("1. Cost of half fluxes, all other fluxes arbitrary (t = 1). The theorem gives a positive cost per half flux and no number; this is a sample.")
def with_flux(L, D, others):
    """a field of the bonds with flux pi in the faces D, random flux elsewhere (or none), random twists"""
    F = rng.uniform(-np.pi, np.pi, (L, L)) if others else np.zeros((L, L)); rest = [p for p in itertools.product(range(L), repeat=2) if p not in D]
    for p in D: F[p] = np.pi
    if others: F[rest[0]] -= F.sum()
    A = np.zeros((L, L, 2))                                  # solve flux(A) = F by least squares (the sum of F is a multiple of 2 pi)
    B = np.zeros((L*L, 2*L*L))
    for b in range(2*L*L): E = np.zeros(2*L*L); E[b] = 1; B[:, b] = faceflux(E.reshape(L, L, 2)).ravel()
    F[rest[1]] -= F.sum(); A = np.linalg.lstsq(B, F.ravel(), rcond=None)[0].reshape(L, L, 2)
    A[0, :, 0] += rng.uniform(-np.pi, np.pi) if others else 0; A[:, 0, 1] += rng.uniform(-np.pi, np.pi) if others else 0
    return A
for L, m, Ns, tries in ((4, 1, (1, 2, 4, 8), 12), (3, 2, (1, 3, 5), 12)):
    for N in Ns:
        g = Gas(L, m, N); e0 = lowest(g.H())[0][0]; worst = 9
        for k in range(tries):
            n = 2*int(rng.integers(1, 3)); D = [tuple(divmod(int(p), L)) for p in rng.choice(L*L-2, n, replace=False)+2]; D = [p for p in D if p not in ((0, 0), (0, 1))]
            A = with_flux(L, D, k % 3 > 0); f = faceflux(A); nh = len(D); assert max(abs(np.cos(f[p])+1) for p in D) < 1e-9 and abs(np.exp(1j*f).prod()-1) < 1e-9
            worst = min(worst, (lowest(g.H(A))[0][0]-e0)/nh)
        check(f"{L}x{L}, {m} orbitals, {N} holes: smallest cost per half flux", worst, 1e-3, True)
print("   A pair of half fluxes in the presence of a twist (a case in which nothing is proved): its lowest energy minus the lowest energy without half fluxes, over the four signs round the torus")
def pair(L, dx, dy, tw):
    """half fluxes in the faces (0,0) and (dx,dy) (none for (0,0)) and the twist tw"""
    A = np.zeros((L, L, 2)); A[:, :, 0] += tw[0]/L; A[:, :, 1] += tw[1]/L
    for x in range(dx): A[x+1, 0, 1] += np.pi
    for y in range(dy): A[dx, y+1, 0] += np.pi
    f = np.cos(faceflux(A)); D = {(0, 0), (dx, dy)} if (dx, dy) != (0, 0) else set(); assert all(abs(f[p]-(-1 if p in D else 1)) < 1e-9 for p in itertools.product(range(L), repeat=2)); return A
for N in (1, 2, 4):
    g = Gas(4, 1, N)
    for ph in ((np.pi/2, 0), (np.pi/2, np.pi/2)):
        low = lambda dx, dy: min(lowest(g.H(pair(4, dx, dy, (ph[0]+np.pi*a, ph[1]+np.pi*b))))[0][0] for a in (0, 1) for b in (0, 1))
        check(f"4x4, {N} holes, twist ({ph[0]:.2f}, {ph[1]:.2f}): cost of a pair", min(low(dx, dy) for dx, dy in ((1, 0), (0, 1), (1, 1), (2, 0), (0, 2), (2, 1), (1, 2), (2, 2)))-low(0, 0), 1e-3, True)
g = Gas(4, 1, 4); s = rng.choice((0, np.pi), (4, 4)); A = np.zeros((4, 4, 2)); A[:, :, 0] = np.roll(s, -1, 0)-s; A[:, :, 1] = np.roll(s, -1, 1)-s
check("CONTROL: fluxes 2 pi (tubes h/e) cost nothing", abs(lowest(g.H(A))[0][0]-lowest(g.H())[0][0]), 1e-9)

print(f"   (peak memory so far {peak():.0f} MB)"); print("2. Line at zero energy: |<N+1| b* |N>|^2 against (N+1)/M (1 - N/M)")
for L, m, N in ((4, 1, 1), (4, 1, 3), (4, 1, 6), (3, 2, 2), (3, 2, 4)):
    g0, g1 = Gas(L, m, N), Gas(L, m, N+1); p0, p1 = np.abs(lowest(g0.H())[1][:, 0]), np.abs(lowest(g1.H())[1][:, 0]); k = np.nonzero(~g0.c & 1)[0]
    w = (p1[np.searchsorted(g1.c, g0.c[k] | 1)]@p0[k])**2; M = L*L*m; b = (N+1)/M*(1-N/M); print(f"    {L}x{L}, {m} orbitals, {N} -> {N+1}: {w:.4f}  bound {b:.4f}"); check("line minus bound", w-b, 1e-12)
p = np.zeros(4); g0, g1 = Gas(4, 1, 0), Gas(4, 1, 1); check("no doping: the line is 1/M", abs(np.abs(lowest(g1.H())[1][0, 0])**2-1/16), 1e-9)

print(f"   (peak memory so far {peak():.0f} MB)"); print("3. Lemma on sound: [n_q, s_q* s_0] = s_0* s_0 - s_q* s_q, and the bound on the lowest level at momentum q that follows from it")
L, N = 4, 3; G = [Gas(L, 1, n) for n in (N-1, N)]; q = np.array([2*np.pi/L, 0]); ph = np.array([np.exp(-1j*(q@np.array(divmod(i, L)))) for i in range(L*L)])
def s_op(f):
    R, C, Z = [], [], []
    for i in range(L*L): k = np.nonzero(G[1].c >> i & 1)[0]; R.append(np.searchsorted(G[0].c, G[1].c[k] ^ (1 << i))); C.append(k); Z.append(np.full(len(k), f[i]))
    return sp.csr_matrix((np.concatenate(Z), (np.concatenate(R), np.concatenate(C))), shape=(len(G[0].c), len(G[1].c)))
s0, sq = s_op(np.ones(L*L)), s_op(ph); nq = sp.diags(np.array([sum(ph[i] for i in range(L*L) if c >> i & 1) for c in G[1].c])); B = sq.conj().T@s0
check("commutator", abs(nq@B-B@nq-(s0.conj().T@s0-sq.conj().T@sq)).max(), 1e-12)
H = G[1].H(); (e0,), Psi = lowest(H); Psi = Psi[:, 0]; x = nq@Psi; feyn = (np.vdot(x, H@x)/np.vdot(x, x)).real-e0; lhs = abs(np.vdot(Psi, (nq@B-B@nq)@Psi)); rhs = np.linalg.norm(nq.conj()@Psi)*np.linalg.norm(B@Psi)+np.linalg.norm(x)*np.linalg.norm(B.conj().T@Psi)
check("left side of the uncertainty relation minus right side", lhs-rhs, 1e-9); print(f"    a level at momentum 2 pi/4 at most {feyn:.3f} t above the ground state")

print(f"   (peak memory so far {peak():.0f} MB)"); print("4. Without tubes: lowest energy on the 4 x 4 torus with N_e even or odd, flux 0 or h/2e (one orbital; unpaired electrons from the exact many-body space)")
def fock(n, terms):
    """quadratic fermion operator: terms (coefficient, kind, i, j), kind 'hop' = f*_i f_j + h.c., 'pair' = f*_i f*_j + h.c., 'n' = f*_i f_i"""
    d = 1 << n; st = np.arange(d); cnt = np.zeros((n, d), dtype=np.int8)
    for i in range(1, n): cnt[i] = cnt[i-1]+(st >> (i-1) & 1)
    H = sp.csr_matrix((d, d), dtype=complex); diag = np.zeros(d)
    for z, kind, i, j in terms:
        if kind == 'n': diag += z*(st >> i & 1); continue
        k = st[((st >> j & 1) == (kind == 'hop')) & ((st >> i & 1) == 0)]; s1 = k ^ (1 << j); sg = (-1.)**(cnt[j][k]+cnt[i][s1]); H = H+sp.csr_matrix((z*sg, (s1 | (1 << i), k)), shape=(d, d))
    return H+H.conj().T+sp.diags(diag)
par = lambda n: np.array([bin(c).count('1') & 1 for c in range(1 << n)])
E = {}; pr = par(16); N16 = 1 << 16; st16 = np.arange(N16, dtype=np.int32); cnt16 = [None]*16; acc = np.zeros(N16, dtype=np.int8)
for i in range(16): cnt16[i] = acc & 1; acc = acc+(st16 >> i & 1).astype(np.int8)
number = acc.astype(float)
def term(kind, i, j):
    """f*_i f_j ('hop') or f*_i f*_j ('pair') on 16 sites: list of source states, target states and signs"""
    k = st16[((st16 >> j & 1) == (kind == 'hop')) & ((st16 >> i & 1) == 0)]; s1 = k ^ (1 << j); return k, s1 | (1 << i), (1-2*(cnt16[j][k] ^ cnt16[i][s1])).astype(np.int8)
for h in itertools.product((0, 1), repeat=2):
    T = []
    for x, y in itertools.product(range(4), repeat=2):
        r = 4*x+y; a, b = 4*((x+1) % 4)+y, 4*x+(y+1) % 4; u = -1 if h[0] and x == 3 else 1; w = -1 if h[1] and y == 3 else 1
        T += [(u*.5,)+term('hop', a, r), (-u*.5j,)+term('pair', a, r), (w*.5,)+term('hop', b, r), (-w*.5,)+term('pair', b, r)]
    for p in (0, 1):
        mask = pr == p
        def mv(v):
            v = np.where(mask, v.ravel(), 0); o = number*v
            for z, k, t1, sg in T: o[t1] += z*(sg*v[k]); o[k] += np.conj(z)*(sg*v[t1])
            return o
        E[h, p] = sl.eigsh(sl.LinearOperator((N16, N16), matvec=mv, dtype=complex), k=1, which='SA', ncv=16, tol=1e-7, v0=mask*rng.normal(size=N16).astype(complex), return_eigenvectors=False)[0]
base = min(E.values()); print("    lowest level, even / odd, for the four signs round the torus:", "  ".join(f"{h}: {E[h, 0]-base:.3f} / {E[h, 1]-base:.3f}" for h in itertools.product((0, 1), repeat=2)))
check("signs (+,+): odd number lower, otherwise even number lower (violations)", int(E[(0, 0), 1] > E[(0, 0), 0])+sum(int(E[h, 0] > E[h, 1]) for h in ((0, 1), (1, 0), (1, 1))), .5)
g = Gas(4, 1, 7); tw = {}
for h in itertools.product((0, 1), repeat=2): A = np.zeros((4, 4, 2)); A[3, :, 0] = np.pi*h[0]; A[:, 3, 1] = np.pi*h[1]; tw[h] = lowest(g.H(A))[0][0]
for w in (.2, 20.):
    for p in (0, 1):
        f = lambda k: min(tw[((h[0]+k) % 2, h[1])]+w*E[h, p] for h in tw); d = f(1)-f(0); vac = {h: min(E[h, 0], E[h, 1]) for h in tw}
        print(f"    7 holes, w = {w:4.1f} t, N_e {'odd ' if p else 'even'}: E(h/2e) - E(0) = {d:+.3f} t"); check("sign: plus for odd, minus for even (0 = yes)", float((d > 0) != (p == 1)), .5)

print(f"   (peak memory so far {peak():.0f} MB)"); print("5. Weak coupling to a gas of holes: two open chains with end modes on one line of sites, one or two holes that move over all sites")
def chains(l, nh, lam, mu=.3, join=0.0, gap=1, t=.4):
    """fermions f on 2l sites (two chains), bosons on 2l+gap sites; returns the 4 lowest levels for an even number of f, the gap of the holes, and the
    part of (i gamma gamma') times the ground state in the two lowest levels"""
    n = 2*l; st = list(range(l))+list(range(l+gap, 2*l+gap)); K = 2*l+gap; C = list(itertools.combinations(range(K), nh)); ix = {c: i for i, c in enumerate(C)}; Hb = sp.lil_matrix((len(C),)*2)
    for c in C:
        for x in range(K-1):
            for a, b in ((x, x+1), (x+1, x)):
                if a in c and b not in c: Hb[ix[tuple(sorted(set(c)-{a} | {b}))], ix[c]] -= t
    nx = [sp.diags([float(x in c) for c in C]) for x in range(K)]; ev = np.nonzero(par(n) == 0)[0]; cut = lambda T: fock(n, T).real.tocsr()[ev][:, ev]; one = sp.identity(len(ev)); bonds = [(i, i+1) for i in range(n-1) if i != l-1]
    Hf = cut([(mu, 'n', i, 0) for i in range(n)]+[(.5, k, j, i) for i, j in bonds for k in ('hop', 'pair')]+([(join, k, l, l-1) for k in ('hop', 'pair')] if join else []))
    Hb = Hb.tocsr(); W = [(st[i], cut([(1.0, 'n', i, 0)])+(cut([(.5, 'hop', i+1, i), (-.3, 'pair', i+1, i)]) if (i, i+1) in bonds else 0*one)) for i in range(n)]; W = [(nx[x].diagonal()[:, None], X) for x, X in W]; shape = (len(C), len(ev))
    def mv(v):
        v = v.reshape(shape); o = Hb@v+(Hf@v.T).T
        for d0, X in W: o = o+lam*d0*(X@v.T).T
        return o.ravel()
    dim = shape[0]*shape[1]; v0 = np.random.default_rng(3).normal(size=dim); e, U = sl.eigsh(sl.LinearOperator((dim, dim), matvec=mv, dtype=float), k=4, which='SA', ncv=18, tol=1e-9, v0=v0); o = np.argsort(e); e, U = e[o], U[:, o]
    hb = np.linalg.eigvalsh(Hb.toarray())
    d = 1 << n; X = sp.identity(d, format='csr'); s = np.arange(d)                       # a = i gamma(left end of chain 1) gamma(left end of chain 2), modes of the uncoupled chains for hopping = pairing
    def gam(i): sg = np.array([(-1.)**bin(c & ((1 << i)-1)).count('1') for c in range(d)]); return sp.csr_matrix((sg, (s ^ (1 << i), s)), shape=(d, d))
    gR = lambda i: gam(i)@sp.diags(1-2.*(s >> i & 1))                                      # f - f* up to sign; gam = f + f*
    def zero(lo, F): z = np.array([(-mu)**k for k in range(l)]); z /= np.linalg.norm(z); return sum(z[k]*F(lo+k) for k in range(l))
    best = 0
    for F in (gam, gR):
        a = (zero(0, F)@zero(l, F))[ev][:, ev]; v = (a@U[:, 0].reshape(shape).T).T.ravel(); best = max(best, np.linalg.norm(U[:, :2].T@v)**2/np.linalg.norm(v)**2)
    return e-e[0], hb[1]-hb[0], best
tab = {}
for nh, ls in ((1, (3, 4, 5, 6, 7)), (2, (3, 4, 5, 6))):
    for l in ls:
        e, gh, wt = chains(l, nh, .3); e0, _, _ = chains(l, nh, 0.0); tab[nh, l] = e[1]; rel = e[1]/gh; print(f"    {nh} hole(s), chains of {l}: second level {e[1]:.2e} (without coupling {e0[1]:.1e}), third {e[2]:.3f}, gap of the holes {gh:.3f}, weight of gamma gamma' x ground state in the two lowest levels {wt:.3f}")
        check("gamma gamma' x ground state outside the two lowest levels", 1-wt, .15)
check("one hole: second level, chains of 7 over chains of 3", tab[1, 7]/tab[1, 3], .15); check("two holes: second level, chains of 6 over chains of 3", tab[2, 6]/tab[2, 3], .3)
check("two holes, chains of 6: second level over the gap of the holes", rel, .1)
e, gh, _ = chains(5, 1, .3, join=.5); check("CONTROL, the inner ends joined: second level over the gap of the holes (no second low level)", e[1]/gh, .5, True)
e, gh, w = chains(5, 1, .3, mu=2.5); check("CONTROL, trivial chains: second level over the gap of the holes", e[1]/gh, .5, True); check("CONTROL, trivial chains: weight of gamma gamma' x ground state in the two lowest levels", w, .5)
print(f"peak memory {peak():.0f} MB"); print("ALL PASSED" if not bad else "FAILED: "+"; ".join(bad)); sys.exit(1 if bad else 0)
