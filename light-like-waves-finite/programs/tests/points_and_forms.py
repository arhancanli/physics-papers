# Tests of the steps with random points. Not part of the proof. Every block has a control that must fail.
import numpy as np, itertools
rng = np.random.default_rng(20261222); good = True
print('1. decomposition F = R + Y of Section 5.1 (extra points only), on random histories (theta graph: 2 sites, 3 links)')
wo = wc = 0.
for case in range(300):
    M = 4; tau = 1.; beta = M*tau; N = 7; b = rng.uniform(.5, 3); r2 = rng.uniform(2, 8); th = 2/3; al = rng.normal(size=2); h = np.full(3, al[1]-al[0])
    ev = []                                                        # (time, kind, link or None, size, is_extra)
    for l in range(3):
        ends = np.sort(rng.uniform(0, beta, size=max(1, rng.poisson(r2*beta)))); first = np.arange(M)+rng.uniform(size=M)
        ev += [(t, 'E', l, int(rng.integers(-1, 2)) if rng.random() < .3 else 0, 1) for t in ends]+[(t, 'E', l, int(rng.integers(-1, 2)) if rng.random() < .3 else 0, 0) for t in first]
    for p in range(3): ev += [(t, 'R', p, int(rng.integers(-3, 4)), 0) for t in rng.uniform(0, beta, size=rng.poisson(3*M))]
    ev += [(t, 'H', int(rng.integers(3)), int(rng.choice([-1, 1])), 0) for t in rng.uniform(0, beta, size=rng.poisson(4))]
    ev.sort(key=lambda e: e[0]); loops = [(0, 1), (1, 2), (2, 0)]
    # close the path: total jump of each link must vanish; add one hop event per link just before beta
    tot = np.zeros(3)
    for t, k, i, s, x in ev:
        if k == 'E': tot[i] += N*s
        elif k == 'H': tot[i] += s
        else: tot[loops[i][0]] += s; tot[loops[i][1]] -= s
    ev += [(beta-1e-9*(3-l), 'H', l, -tot[l], 0) for l in range(3)]
    mids = []
    for l in range(3):
        e = np.array([t for t, k, i, s, x in ev if k == 'E' and i == l and x]); nx = np.r_[e[1:], e[0]+beta]; mids.append((e, (e+nx)/2, nx-e))
    def D(l, t):                                                   # signed distance from t to the midpoint of its gap
        e, m, G = mids[l]; k = np.searchsorted(e, t, side='right')-1; return m[k]-t if k >= 0 else m[-1]-beta-t
    nu = rng.integers(-3, 4, size=3).astype(float); F2 = R = Y = 0.; t0 = 0.; rho = r2/b; Q = lambda n: np.array([n.sum(), -n.sum()])
    V = [(G+np.roll(G, 1))/2 for e, m, G in mids]
    for t, k, i, s, x in ev:
        Y += th*rho*(-(al@Q(nu)))*(t-t0); t0 = t
        if k == 'E':
            if x: j = np.argmin(abs(mids[i][0]-t)); F2 += h[i]*nu[i]/b; R += h[i]*nu[i]/b*(1-th*r2*V[i][j])
            nu[i] += N*s; Y -= th*rho*h[i]*N*s*D(i, t)
        elif k == 'H': nu[i] += s; Y -= th*rho*h[i]*s*D(i, t)
        else:
            u, v = loops[i]; nu[u] += s; nu[v] -= s; R -= th*rho*s*(h[u]*D(u, t)-h[v]*D(v, t))
    Y += th*rho*(-(al@Q(nu)))*(beta-t0); wo = max(wo, abs(F2-R-Y)/(1+abs(F2))); wc = max(wc, abs(F2-R)/(1+abs(F2)))
print('   largest relative error %.1e ; control, Y left out: %.2f' % (wo, wc)); good &= wo < 1e-6 and wc > .1
print('2. averages over a Poisson process of rate 1')
acc = []
for _ in range(20): G = rng.exponential(size=(2, 200000)); V = G.mean(0); acc.append([((1-2/3*V)**2).mean(), ((G[0]-G[1])**2/4).mean(), (G[0]**2).mean(), ((1-V)**2).mean()])
a, D2, G2, c = np.mean(acc, axis=0)
print('   E(1-2V/3)^2 = %.4f (1/3), E D^2 = %.4f (1/2), E G^2 = %.4f (2) ; control, factor 1 instead of 2/3: %.4f (1/2)' % (a, D2, G2, c)); good &= abs(a-1/3) < 3e-3 and abs(D2-.5) < 5e-3 and c > .45
print('3. shift bound (Lemma 3.2): |Z(electric and ring integers shifted)| <= Z(0), one plaquette, exact matrices')
def sys_(N):
    w = 2*np.pi/N; st = np.array(list(itertools.product(range(N), repeat=4))); f = np.exp(1j*w*np.outer(np.arange(N), np.arange(N)))/np.sqrt(N); F = f
    for _ in range(3): F = np.kron(F, f)
    X = (st@np.array([1, 1, -1, -1])) % N; inc = np.array([[1, 0, 0, 1], [-1, 1, 0, 0], [0, -1, -1, 0], [0, 0, 1, -1]]); return N, w, st, F, X, (st@inc.T) % N
def Zs(S, b, seq, cs, U):
    N, w, st, F, X, Q = S; s1 = (2*np.pi)**2*b/N**2; k = np.arange(-40, 41); e, U = U; M = np.eye(len(st), dtype=complex)
    for (typ, i, dt), c in zip(seq, cs):
        M = (U*np.exp(-dt*e))@(U.conj().T@M)
        if typ in 'LD': M = sum(np.exp(-(st[:, i]-c+d+N*q)**2/(2*b)) for q in range(-6, 7) for d in ((1, -1) if typ == 'D' else (0,)))[:, None]*M
        else: M = (F*(np.exp(-s1*(k-c)**2/2)[None, :]*np.exp(1j*w*np.outer(X, k))).sum(1))@(F.conj().T@M)
    return np.trace(M)
worst = 0.; cv = 0; nc = 0
for N, b in ((3, .7), (3, 1.5), (4, 1.2)):
    S = sys_(N); _, w, st, F, X, Q = S
    U = np.linalg.eigh(np.diag((Q != 0).sum(1)*.6)-.4*(F*np.cos(w*st).sum(1))@F.conj().T); U = (U[0]-U[0].min(), U[1])
    for ctl in (0, 1):
        for _ in range(60):
            seq = [('L', rng.integers(4), rng.exponential(.5)) if rng.random() < .6 else ('K', 0, rng.exponential(.5)) for _ in range(rng.integers(3, 9))]; cs = rng.normal(size=len(seq))*rng.choice([.3, 1.5])
            if ctl: seq = [('L' if m == 0 else 'D', 0, dt) for m, (_, _, dt) in enumerate(seq)]; cs = np.r_[0., np.ones(len(seq)-1)]
            bb = .15 if ctl else b; r = abs(Zs(S, bb, seq, cs, U))/abs(Zs(S, bb, seq, 0*cs, U))
            if ctl: cv += r > 1+1e-9; nc += 1
            else: worst = max(worst, r)
print('   180 cases, largest ratio %.6f <= 1 ; control, well W(y-1)+W(y+1) with negative Fourier coefficients: violated in %d of %d cases' % (worst, cv, nc)); good &= worst <= 1+1e-9 and cv > 0
print('4. quadratic form bounds (6.1), (6.2) with extra points, torus 3^3, 3 blocks: smallest eigenvalue of the difference')
L = 3; TB = 3; Vs = list(itertools.product(range(L), repeat=3)); sh = lambda v, i: tuple((v[k]+(k == i)) % L for k in range(3))
lk = {x: n for n, x in enumerate((v, i) for v in Vs for i in range(3))}; pl = [(v, i, j) for v in Vs for i, j in ((0, 1), (1, 2), (0, 2))]; pid = {p: n for n, p in enumerate(pl)}
dp = [[(lk[v, i], 1), (lk[sh(v, i), j], 1), (lk[sh(v, j), i], -1), (lk[v, j], -1)] for v, i, j in pl]
dc = [[(pid[sh(v, 0), 1, 2], 1), (pid[v, 1, 2], -1), (pid[sh(v, 1), 0, 2], -1), (pid[v, 0, 2], 1), (pid[sh(v, 2), 0, 1], 1), (pid[v, 0, 1], -1)] for v in Vs]
pt = [[(p, f) for p in range(len(pl)) for m, f in dp[p] if m == l] for l in range(len(lk))]; dv = [[(lk[v, i], 1) for i in range(3)]+[(lk[tuple((v[k]-(k == i)) % L for k in range(3)), i], -1) for i in range(3)] for v in Vs]
def form(kind, g, b, mring, mex, kf0, ks0, ep, epp, m0, mult):
    # kind L: 'faces' = links (rigid variable nu), 'edges' = plaquettes (ring integers); kind T: the dual roles
    faces, edges, inc, cells = (len(lk), len(pl), pt, dv) if kind == 'L' else (len(pl), len(lk), dp, dc)
    unit = (N_*N_) if kind == 'L' else 4*np.pi**2; s1 = 4*np.pi**2/g
    wfirst, wextra, wq = (1/(4*b), 1/(2*b), s1/2) if kind == 'L' else (1/(4*s1), 1/(2*s1), b/2)
    pts = [sorted([(j+rng.random(), 0) for j in range(TB)]+[(t, 1) for t in rng.uniform(0, TB, size=rng.poisson(mex*TB))]) for _ in range(faces)]
    q = [(e, t) for e in range(edges) for t in rng.uniform(0, TB, size=rng.poisson(mring*TB))]; cnt = np.zeros((edges, TB)); by = {}
    off = np.r_[0, np.cumsum([len(x) for x in pts])]; nx = off[-1]; n = nx+len(q)
    for a, (e, t) in enumerate(q): cnt[e, int(t)] += 1; by.setdefault(e, []).append((nx+a, t))
    M = np.zeros((n, n)); i = np.arange(n); M[i, i] = np.r_[[wextra if x else wfirst for f in pts for t, x in f], np.full(len(q), wq)]; lam = lambda m: min(1., m0/max(m, 1e-9))
    for c in cells:
        for j in range(TB):
            r = np.zeros(n)
            for f, e in c:
                k = next(k for k, (t, x) in enumerate(pts[f]) if t >= j); r[off[f]+k] += e; t1 = pts[f][k][0]
                for ed, s in inc[f]:
                    for a, t in by.get(ed, ()):
                        if j < t < t1: r[a] -= e*s
            m = max(cnt[ed, j] for f, e in c for ed, s in inc[f]); M -= mult*kf0*lam(m)/unit*np.outer(r, r)
    for f in range(faces):
        K = len(pts[f])
        for k in range(K):
            r = np.zeros(n); k2 = (k+1) % K; t0 = pts[f][k][0]; t1 = pts[f][k2][0]+(TB if k2 == 0 else 0); r[off[f]+k2] += 1; r[off[f]+k] -= 1; j = int(t0)
            for ed, s in inc[f]:
                for a, t in by.get(ed, ()):
                    if t0 < t < t1 or t0 < t+TB < t1: r[a] -= s
            m = max(cnt[ed, x] for ed, s in inc[f] for x in (j, (j+1) % TB)); M -= mult*ks0*lam(m)/unit*np.outer(r, r)
    return np.linalg.eigvalsh(M)[0]
lo = 9.; hi = -9.
for kind in 'LT':
    for g, b, mr, mx, ep, epp, split in ((50, 3, 1, .7, .3, .3, .5), (200, 1, 1.5, 1., 1., .5, .2), (20, 30, .7, 1.5, .2, .2, .8), (60, .5, 1.5, .4, .5, 1., .5)):
        N_ = np.sqrt(g*b); kf = split*g/4/(12*(1+ep)); ks = (1-split)*g/4/(4*(1+epp)); m0 = 2*np.pi**2*b/(48*(1+1/ep)*kf+32*(1+1/epp)*ks)
        lo = min(lo, form(kind, g, b, mr, mx, kf, ks, ep, epp, m0, 1)); hi = max(hi, form(kind, g, b, mr, mx, kf, ks, ep, epp, m0, 60))
print('   smallest eigenvalue %.2e >= 0 ; control, constants x 60: at most %.2e < 0' % (lo, hi)); good &= lo > -1e-9 and hi < 0
print('5. elements: number of neighbours and of connected sets, against 38 and (38e)^(n-1)')
def nb(e):
    k, v, i, j = e; out = set(); vs = [v] if k == 'F' else [v, tuple(v[a]+(a == i) for a in range(3))]
    for x in vs:
        for dj in (-1, 0, 1):
            out.add(('F', x, 0, j+dj))
            for a in range(3): out.add(('S', x, a, j+dj)); out.add(('S', tuple(x[c]-(c == a) for c in range(3)), a, j+dj))
    out.discard(e); return out
for e0 in (('S', (0, 0, 0), 0, 0), ('F', (0, 0, 0), 0, 0)):
    sets = {frozenset([e0])}; r = []
    for n in range(2, 5):
        sets = {s | {x} for s in sets for e in s for x in nb(e) if x not in s}; r.append(len(sets))
    print('  ', 'spatial' if e0[0] == 'S' else 'full   ', 'neighbours', len(nb(e0)), ' connected sets of size 2, 3, 4:', r, ' bounds', [round((38*np.e)**(n-1)) for n in (2, 3, 4)]); good &= len(nb(e0)) <= 38 and all(x <= (38*np.e)**(n-1) for n, x in zip((2, 3, 4), r))
print('6. time filter: a_T with -a_T\' = 2 x (cubic B-spline on [-T,T]) ; int a_T sin(wt) dt against (1 - sinc^4(wT/4))/w')
T = 2.7; x = np.linspace(0, T, 400001); u = 2*x/T; M4 = np.where(u < 1, 2/3-u*u+u**3/2, np.where(u < 2, (2-u)**3/6, 0))*2/T; dx = x[1]-x[0]; I = np.r_[0, np.cumsum((M4[1:]+M4[:-1])/2*dx)]; aT = 1-2*I; er = 0
for w in (.3, 1., 2.5, 7., 20.):
    y = aT*np.sin(w*x); er = max(er, abs(((y[1:]+y[:-1])/2*dx).sum()-(1-np.sinc(w*T/4/np.pi)**4)/w))
print('   a_T(0) = %.6f, a_T(T) = %.1e, largest error %.1e ; control, sinc^2: %.2e' % (aT[0], aT[-1], er, abs((1-np.sinc(T/4/np.pi)**4)-(1-np.sinc(T/4/np.pi)**2)))); good &= er < 1e-6 and abs(aT[-1]) < 1e-6
print('RESULT points_and_forms', 'PASS' if good else 'FAIL')
