"""Tests of the exact lemmas on small graphs (4 to 9 sites), dense matrices, floating point.  NOT part of any proof.
usage: python3 tests_small.py [control]      control: five false variants; each of them must be refuted"""
import numpy as np, itertools, resource, sys
rng = np.random.default_rng(7)
CONTROL = sys.argv[1:] == ['control']
def graph(kind):
    if kind == 'cube': return 8, [(i, i ^ b) for i in range(8) for b in (1, 2, 4) if i < i ^ b]
    if kind.startswith('ring'): n = int(kind[4:]); return n, [(i, (i+1) % n) for i in range(n)]
    if kind == '3x3': return 9, [(3*a+b, 3*a+(b+1) % 3) for a in range(3) for b in range(3)] + [(3*a+b, 3*((a+1) % 3)+b) for a in range(3) for b in range(3)]
    n = 7; e = {(i, i+1) for i in range(6)} | {(i, j) for i in range(7) for j in range(i+1, 7) if rng.random() < .4}; return n, sorted(e)
def build(n, edges, D, mu, lam):
    d = 1 << n; idx = np.arange(d); occ = (idx[:, None] >> np.arange(n)) & 1; H = np.zeros((d, d)); diag = -(occ*mu).sum(1).astype(float)
    for (x, y), Dx in zip(edges, D):
        diag += 2*Dx*(occ[:, x]-.5)*(occ[:, y]-.5); m = occ[:, x] != occ[:, y]; H[idx[m], idx[m] ^ (1 << x) ^ (1 << y)] -= 1
    for x in range(n): H[idx, idx ^ (1 << x)] -= lam
    H[idx, idx] += diag; return H, occ, idx
def positive_ground_state(H):          # repeated squaring of the non-negative matrix c-H: every component has a small relative error
    c = np.max(np.diag(H))+1.; M = c*np.eye(len(H))-H; M /= M.max()
    for _ in range(22): M = M@M; M /= M.max()
    p = M.sum(1); p /= np.sqrt(p@p); return p@H@p, p
W = {}
def note(name, value): W[name] = min(W.get(name, np.inf), float(value))      # smallest margin; must be >= -tolerance
def lower(v, occ, idx, x): return np.where(occ[:, x] == 0, v[idx | (1 << x)], 0.)
def raise_(v, occ, idx, x): return np.where(occ[:, x] == 1, v[idx & ~(1 << x)], 0.)
def interacting(kind, D0, mu0, lam, wrong_insert=1.):
    n, E = graph(kind); unif = kind != 'random'; D = [D0]*len(E) if unif else list(rng.uniform(-1, 1, len(E))); mu = np.full(n, mu0) if unif else rng.uniform(-3, 3, n)
    H, occ, idx = build(n, E, D, mu, lam); d = 1 << n; e0, p = positive_ground_state(H); A = H-e0*np.eye(d)
    Sm = np.array([lower(p, occ, idx, x) for x in range(n)]); Sp = np.array([raise_(p, occ, idx, x) for x in range(n)]); R = Sm+Sp; Y = Sp-Sm; a = Sm@p
    ew, U = np.linalg.eigh(A); ew = np.maximum(ew, 0)
    for t in (0., .2, 1.5):                                                  # Lemma 4.5
        X = U*np.exp(-t*ew)@U.T; aa = np.outer(a, a); off = np.ones((n, n), bool) if t else ~np.eye(n, dtype=bool)
        mm, pp, mp, pm = Sp@X@Sm.T, Sm@X@Sp.T, Sp@X@Sp.T, Sm@X@Sm.T            # <S-_x e S-_y> = <S+_x psi, e S-_y psi>, ...
        note('signs', min((aa-mm)[off].min(), (aa-pp)[off].min(), (mp-aa)[off].min(), (pm-aa)[off].min()))
        if t == 0: note('covariance', (Y@Y.T-np.abs(R@R.T-4*aa))[off].min())
    if unif and lam > .01:                                                   # Lemma 4.7: sum rule m/(2 lambda)
        chi = Y@(U[:, 1:]/ew[1:])@(U[:, 1:].T@Y.T); note('sum rule', -abs(chi[0].sum()*lam/a[0]-1))
    for _ in range(6):                                                       # Lemmas 5.1 and 5.2
        T = [x for x in range(n) if rng.random() < .6] or [0]; y2 = (Y[T].sum(0)**2).sum(); m2 = 2*a[T].sum()
        for S in (Sm, Sp):
            w = S[T].sum(0)/p
            for s in (.003, .02, .1, .4, 1.): note('insertion', -s*m2*wrong_insert+2**.5*s*s*(len(T)+y2)-np.log((p*p)@np.exp(-4*s*w)))
        s0 = int(rng.integers(d)); emp = [x for x in T if occ[s0, x] == 0]; co = np.zeros(len(emp)+1)
        for B in range(1 << len(emp)): co[bin(B).count('1')] += p[s0 | sum(1 << x for k, x in enumerate(emp) if B >> k & 1)]/p[s0]
        if len(emp) > 1 and unif and D0 > -.99: z = np.roots(co[::-1]); note('real zeros', 1e-3-np.max(np.abs(z.imag)/np.abs(z)))
        for s in (.1, .5, 2.): note('pointwise', abs(np.polyval(co[::-1], s*(-1+1j)))**2*np.exp(4*s*(co[1] if len(emp) else 0.))-1)
    for th in (1.2, 2., 5.):                                                 # Lemma 5.4: the two bounds for f, with a small threshold
        x, y = E[rng.integers(len(E))]; f = (1 << x) | (1 << y); q = p[idx ^ f]; on = (occ[:, x] == 0) & (occ[:, y] == 1) & (p <= q/th); v = np.where(on, q, 0.); pr = v@v
        if pr > 1e-12:
            ph = occ[:, x]*p; note("f'(0) >= p", (-(v@(A@ph))-pr)/pr)
            for t in (0., .01, .1): note('f <= p/threshold', (pr/th-v@(U@(np.exp(-t*ew)*(U.T@ph))))/pr)
    u = rng.normal(size=d)+1j*rng.normal(size=d); v = u*p; e1 = (v.conj()@A@v).real; e2 = 0.      # (6.3) and (6.4)
    for x, y in E: j = idx[(occ[:, x] == 1) & (occ[:, y] == 0)]; k = j ^ (1 << x) ^ (1 << y); e2 += np.sum(p[j]*p[k]*abs(u[j]-u[k])**2)
    for x in range(n): j = idx[occ[:, x] == 0]; k = j | (1 << x); e2 += lam*np.sum(p[j]*p[k]*abs(u[j]-u[k])**2)
    note('energy formula', -abs(e1/e2-1)); x = int(rng.integers(n)); j = idx[occ[:, x] == 0]; k = j | (1 << x)
    note('(6.4)', np.sum(p[j]*p[k]*abs(u[j]-u[k]))-abs(v.conj()@(1j*Y[x])))
def two_copies(kind, mu, wrong_const=.8, coupling=0., sign=-1):
    n, E = graph(kind); H, occ, idx = build(n, E, [0.]*len(E), np.full(n, mu), 0.); d = 1 << n
    eN = [np.linalg.eigvalsh(H[np.ix_(occ.sum(1) == N, occ.sum(1) == N)])[0] for N in range(n+1)]; N = int(np.argmin(eN)); e0 = min(eN)
    if 0 < N < n:                                                            # Lemma 7.2 and Proposition 7.3 (the sharp form with both excesses)
        sec = idx[occ.sum(1) == N]; w, U = np.linalg.eigh(H[np.ix_(sec, sec)]); ps = np.zeros(d); ps[sec] = abs(U[:, 0]); s0 = sum(lower(ps, occ, idx, x) for x in range(n))/n**.5
        a0 = s0@s0; ref = (ps+s0/a0**.5)/2**.5; m0 = ref@lower(ref, occ, idx, 0); note('reference', 1e-10-abs(m0-.5*(a0/n)**.5)); eref = ref@H@ref-e0
        for _ in range(6):
            h = rng.normal(size=n)+1j*rng.normal(size=n); h *= 10**rng.uniform(-2, .5); X = H.astype(complex)
            for x in range(n): j = idx[occ[:, x] == 0]; k = j | (1 << x); X[j, k] -= h[x]; X[k, j] -= np.conj(h[x])
            om = np.linalg.eigh(X)[1][:, 0]; v = np.array([om.conj()@lower(om, occ, idx, x) for x in range(n)]); g = sum((v[x]-v[y]).imag**2 for x, y in E)
            note('comparison', (om.conj()@H@om).real-e0+eref-wrong_const*m0**2*g)
    if n <= 5:                                                               # Lemma 7.1 and inequality (A.2) in the ground state; two copies = 2^(2n) states
        I = np.eye(d); K = np.kron(H, I)+np.kron(I, H); sm = [np.array([lower(c, occ, idx, x) for c in np.eye(d)]).T for x in range(n)]
        if coupling: B = np.diag(sum(coupling*occ[:, x]*occ[:, y] for x, y in E).astype(float)); K = K+np.kron(B, I)+np.kron(I, B); e0 = np.linalg.eigvalsh(H+B)[0]
        Tb = []; Bb = []
        for x, y in E: c = np.kron(sm[x].T, sm[y])+np.kron(sm[y], sm[x].T); Tb.append(1j*c-1j*c.T); b = sm[x].T@sm[y]; b = b+b.T; Bb.append(np.kron(b, I)+np.kron(I, b))
        for _ in range(4):
            ph = rng.normal(size=len(E))*rng.choice([.3, 1.5]); note('fold', np.linalg.eigvalsh(K+sum((1-np.cos(q))*B-np.sin(q)*T for q, B, T in zip(ph, Bb, Tb)))[0]-2*e0)
        if not coupling:
            w, U = np.linalg.eigh(K); P = U[:, 0]
            if w[1]-w[0] > 1e-6:
                for _ in range(4):
                    f = rng.normal(size=len(E)); Wf = sum(q*T for q, T in zip(f, Tb)); be = rng.normal(size=(n, n)); be -= be.T; Yy = sum(1j*be[x, y]*(np.kron(sm[x].T, sm[y])+np.kron(sm[y], sm[x].T)) for x in range(n) for y in range(n) if x != y)
                    yP = Yy@P; lhs = 2*(yP.conj()@(Wf@P)).real; note('(A.2)', 2*(yP.conj()@(K@yP)-w[0]*(yP.conj()@yP)).real*sum(q*q*(P.conj()@(B@P)).real for q, B in zip(f, Bb))-lhs**2)
def result(tol=1e-8): return [k for k, v in W.items() if v < -tol]
if CONTROL:
    out = {}
    def variant(name, key, f):
        W.clear(); f(); out[name] = W.get(key, 0.) < -1e-6; print('%-62s %s (%.3g)' % (name, 'refuted' if out[name] else 'NOT REFUTED', W.get(key, 0.)))
    variant('signs of Lemma 4.5 for D = -1.7', 'signs', lambda: [interacting(k, -1.7, 0., .05) for k in ('ring8', 'cube')])
    variant('signs of Lemma 4.5 for D = -2.5 in a field', 'signs', lambda: [interacting('cube', -2.5, .3, .1)])
    variant('insertion bound with 2.5 m in the place of m', 'insertion', lambda: [interacting(k, .3, .5, .1, wrong_insert=2.5) for k in ('ring8', 'cube')])
    variant('comparison with 300 in the place of 4/5', 'comparison', lambda: [two_copies(k, .3, wrong_const=300.) for k in ('ring8', 'cube') for _ in range(4)])
    variant('two copies with an attraction -3 n_x n_y in each copy', 'fold', lambda: [two_copies(k, mu, coupling=-3.) for k in ('ring4', 'ring5') for mu in (-4., -3.5, -3., -2.5)])
    ok = all(out.values()); print('RESULT CONTROLS REFUTED' if ok else 'RESULT FAIL'); sys.exit(0 if ok else 1)
cases = 0
for i in range(60):
    kind = ('cube', 'ring8', '3x3', 'random', 'ring5')[i % 5]; interacting(kind, rng.uniform(-1, 1) if i % 6 else rng.choice([-1., 0., 1.]), rng.uniform(-3, 3), 10**rng.uniform(-1.8, 0)); cases += 1
for kind in ('ring4', 'ring5', 'ring8', 'cube'):
    for mu in (-1.2, 0., .7, 1.5): two_copies(kind, mu); cases += 1
for k, v in W.items(): print('%-20s smallest margin %.3g' % (k, v))
bad = result(); print('cases', cases); print('memory MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//(1 << 20 if sys.platform == 'darwin' else 1 << 10), file=sys.stderr); print('RESULT PASS' if not bad else 'RESULT FAIL %s' % bad); sys.exit(0 if not bad else 1)
