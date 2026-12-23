#!/usr/bin/env python3
"""Matrices in the occupation basis, double precision (numpy). Shares no code with fold_exact.py.

  fold_numeric.py              all checks; last line RESULT PASS or RESULT FAIL
  fold_numeric.py control X    X = attraction, neighbour, signs, canonical, integer-filling: one hypothesis altered; must end with REFUSED
  fold_numeric.py figure       coordinates of the points in Figure 1

A  ground states of random systems: Theorem 5 (all four sites; it contains Theorem 1), the corollary on number fluctuations, Theorem 2
B  the fold itself: the Hamiltonian of two copies written down in the occupation basis of P and M
C  thermal states with a chemical potential: Theorem 5; canonical partition functions: the trace inequality
D  rings with a periodic potential: the corollary in one dimension
E  the examples of Table 1, the complete graph, and the sign of the charge gap for attraction
"""
import sys, itertools, resource
import numpy as np
TOL = 2e-9; failures = []
def report(what, good, extra=''):
    print('%-6s%s  %s' % ('ok' if good else 'WRONG', what, extra)); failures.extend([] if good else [what])

class Fock:
    """all configurations of N bosons on V sites, cap[x] = largest occupation of x"""
    store = {}
    def __new__(cls, V, N, cap):
        key = (V, N, tuple(cap))
        if key not in cls.store:
            s = object.__new__(cls); s.V, s.N, s.cap = V, N, key[2]; s.conf = []
            def fill(x, left, c):
                if x == V:
                    if left == 0: s.conf.append(tuple(c))
                    return
                for k in range(min(left, cap[x]) + 1): fill(x + 1, left - k, c + [k])
            fill(0, N, []); s.idx = {c: i for i, c in enumerate(s.conf)}; s.occ = np.array(s.conf, float).reshape(len(s.conf), V); s.lad = {}
            cls.store[key] = s
        return cls.store[key]
    def lower(s, x):
        """matrix of a_x from N to N-1 particles"""
        if x not in s.lad:
            to = Fock(s.V, s.N - 1, s.cap); A = np.zeros((len(to.conf), len(s.conf)))
            for j, c in enumerate(s.conf):
                if c[x]: d = list(c); d[x] -= 1; A[to.idx[tuple(d)], j] = np.sqrt(c[x])
            s.lad[x] = A
        return s.lad[x]

class System:
    def __init__(s, t, v, U, W=None):
        s.t, s.v, s.U = np.array(t, float), np.array(v, float), np.array(U, float); s.V = len(v); s.W = W; s.memo = {}
    def cap(s, N): return tuple(1 if np.isinf(u) else N for u in s.U)
    def space(s, N): return Fock(s.V, N, s.cap(99))
    def ham(s, N):
        f = s.space(N); u = np.where(np.isinf(s.U), 0, s.U); D = f.occ@s.v + (f.occ*(f.occ - 1))@u/2
        if s.W is not None: D = D + np.einsum('ix,xy,iy->i', f.occ, np.triu(s.W, 1), f.occ)
        H = np.diag(D)
        if N:
            L = [f.lower(x) for x in range(s.V)]
            for x, y in zip(*np.nonzero(s.t)): H -= s.t[x, y]*L[x].T@L[y]
        return H
    def spec(s, N):
        if N not in s.memo: s.memo[N] = np.linalg.eigh(s.ham(N))
        return s.memo[N]
    def E(s, N, k=0): return s.spec(N)[0][k]
    def gaps(s, N): return s.E(N, 1) - s.E(N), s.E(N + 1) + s.E(N - 1) - 2*s.E(N)       # neutral, charge

def moments(s, rho):
    """rho = {N: density matrix}; one-particle matrix g and two-particle array G[x,u,y,v] = <a_x* a_u* a_y a_v>"""
    V = s.V; g = np.zeros((V, V)); G = np.zeros((V,)*4)
    for N, r in rho.items():
        if N == 0: continue
        f = s.space(N); L = np.array([f.lower(x) for x in range(V)]); g += np.einsum('xij,jk,yik->xy', L, r, L, optimize=True)
        if N > 1 and len(s.space(N - 2).conf):
            K = Fock(V, N - 1, f.cap); Q = np.array([[K.lower(x)@L[u] for u in range(V)] for x in range(V)]); G += np.einsum('xuij,jk,yvik->xuyv', Q, r, Q, optimize=True)
    return g, G
def ground(s, N): p = s.spec(N)[1][:, 0]; return {N: np.outer(p, p)}
def slack4(g, G):
    a = np.einsum('xy,uv->xuyv', g, g); b = np.einsum('xv,uy->xuyv', g, g); return min((a + b - G).min(), (G - abs(a - b)).min())
def covariance(g, G): V = len(g); c = np.array([[G[x, y, x, y] - g[x, x]*g[y, y] for y in range(V)] for x in range(V)]); return c + np.diag(np.diag(g))
def slack2(g, G): c = covariance(g, G); V = len(g); return min(g[x, y]**2 - abs(c[x, y]) for x in range(V) for y in range(V) if x != y)

def random_system(r, kind, alter=None, V=None):
    V = V or int(r.integers(2, 6)); t = np.zeros((V, V))
    for x in range(1, V):
        y = int(r.integers(0, x)); t[x, y] = t[y, x] = np.exp(r.normal(0, .8))
        for y in range(x):
            if r.random() < .3: t[x, y] = t[y, x] = np.exp(r.normal(0, .8))
    if alter == 'signs': q = np.triu(np.where(r.random((V, V)) < .5, -1, 1), 1); t = t*(q + q.T)
    U = np.exp(r.normal(.8, 1.4, V)); w = r.random(V)
    if kind == 'hard': U[:] = np.inf
    if kind == 'mixed': U[w < .4] = 0; U[w > .7] = np.inf
    if alter == 'attraction': U = -np.exp(r.normal(.3, .8, V))
    W = None
    if alter == 'neighbour': W = (t != 0)*np.exp(r.normal(1, 1, (V, V))); W = np.triu(W, 1) + np.triu(W, 1).T
    s = System(t, r.normal(0, 1.5, V), U, W); top = V - 1 if np.isinf(U).all() else 4 if V < 5 else 3
    return s, int(r.integers(1, max(top, 1) + 1))

def scan(count, seed, alter=None):
    r = np.random.default_rng(seed); one = []; two = []; reg = []; tot = []; ch = []; top = []; kinds = ['soft', 'hard', 'mixed'] if alter not in ('attraction',) else ['soft']
    for i in range(count):
        s, N = random_system(r, kinds[i % len(kinds)], alter)
        if len(s.space(N + 1).conf) == 0 or len(s.space(N).conf) < 2: continue
        n, c = s.gaps(N); two.append((n - c)/max(1, abs(n))); ch.append((n, c))
        if n < 1e-6: continue                                    # degenerate ground state (altered systems only)
        g, G = moments(s, ground(s, N)); one.append(slack4(g, G)); C = covariance(g, G); B = r.random(s.V) < .5
        reg.append((g[np.ix_(B, ~B)]**2).sum() - C[np.ix_(B, B)].sum()); tot.append(N*(1 + np.linalg.eigvalsh(g)[-1]) - abs(C).sum()); top.append((C - np.diag(np.diag(C))).max())
    return [np.array(q) for q in (one, two, reg, tot, ch, top)]
def part_A():
    one, two, reg, tot, ch, top = scan(600, 1)
    report('Theorem 5, %d ground states (soft, hard, mixed), all four sites' % len(one), one.min() > -TOL, 'smallest slack %.1e' % one.min())
    report('number fluctuations of a random region', reg.min() > -TOL, 'smallest slack %.1e' % reg.min())
    report('sum of all |cov| <= N(1+lambda)', tot.min() > -TOL, 'smallest slack %.1e' % tot.min())
    print('note  covariances of different sites: positive in %d of the systems, largest %.1e' % ((top > 1e-6).sum(), top.max()))
    report('Theorem 2, neutral gap >= charge gap, %d systems' % len(two), two.min() > -TOL, 'smallest relative slack %.1e' % two.min())

def folded(s, n):
    """two copies, n particles in total, in the occupation basis of P_1..P_V, M_1..M_V (finite U only)"""
    V = s.V; f = Fock(2*V, n, (n,)*(2*V)); H = np.zeros((len(f.conf),)*2)
    for j, c in enumerate(f.conf):
        p, m = c[:V], c[V:]
        H[j, j] = sum(s.v[x]*(p[x] + m[x]) + s.U[x]/4*(p[x]*(p[x] - 1) + m[x]*(m[x] - 1) + 4*p[x]*m[x]) for x in range(V))
        for off in (0, V):
            for x, y in zip(*np.nonzero(s.t)):
                if c[off + y]: d = list(c); d[off + y] -= 1; d[off + x] += 1; H[f.idx[tuple(d)], j] -= s.t[x, y]*np.sqrt(c[off + y]*(c[off + x] + 1))
        for x in range(V):
            for a, b in ((x, V + x), (V + x, x)):                # two particles of kind b become two of kind a
                if c[b] > 1: d = list(c); d[b] -= 2; d[a] += 2; H[f.idx[tuple(d)], j] -= s.U[x]/4*np.sqrt(c[b]*(c[b] - 1)*(c[a] + 1)*(c[a] + 2))
    return H, f.occ[:, V:].sum(1).astype(int) % 2
def part_B():
    r = np.random.default_rng(2); spec = off = even = odd = 0.; low = 1.
    for _ in range(40):
        s, _ = random_system(r, 'soft', V=int(r.integers(2, 4))); N = int(r.integers(1, 3 if s.V == 3 else 4)); H, par = folded(s, 2*N)
        a = np.linalg.eigvalsh(H); b = np.sort(np.concatenate([np.add.outer(s.spec(k)[0], s.spec(2*N - k)[0]).ravel() for k in range(2*N + 1)])); spec = max(spec, abs(a - b).max())
        off = max(off, (H - np.diag(np.diag(H))).max(), abs(H - H.T).max(), abs(H[np.ix_(par == 0, par == 1)]).max())
        for q in (0, 1):
            e, w = np.linalg.eigh(H[np.ix_(par == q, par == q)]); w = w[:, 0]*np.sign(w[:, 0].sum()); low = min(low, w.min())
            if q == 0: even = max(even, abs(e[0] - 2*s.E(N)))
            else: odd = max(odd, abs(e[0] - s.E(N + 1) - s.E(N - 1)))
    report('fold: spectrum of two copies, 40 systems', spec < 1e-8, 'largest difference %.1e' % spec)
    report('fold: off-diagonal elements <= 0, parity of N_M conserved', off < 1e-12)
    report('fold: lowest even level = 2E(N)', even < 1e-8, '%.1e' % even); report('fold: lowest odd level = E(N+1)+E(N-1)', odd < 1e-8, '%.1e' % odd)
    report('fold: both lowest vectors positive', low > 0, 'smallest component %.1e' % low)

def gibbs(s, beta, mu, cut):
    w = {}
    for N in range(cut + 1):
        if len(s.space(N).conf) == 0: break
        e, u = s.spec(N); w[N] = (e - mu*N, u)
    m = min(e.min() for e, _ in w.values()); Z = sum(np.exp(-beta*(e - m)).sum() for e, _ in w.values())
    return {N: (u*np.exp(-beta*(e - m)))@u.T/Z for N, (e, u) in w.items()}
def part_C(control=False):
    r = np.random.default_rng(3); a = []; tr = []; can = []; tail = 0.
    for i in range(120):
        hard = i % 2 == 0; V = int(r.integers(2, 6 if hard else 3)); s, N = random_system(r, 'hard' if hard else 'soft', V=V); beta = np.exp(r.normal(0, .8))
        if not hard: s.U = s.U + 1; s.memo = {}
        N = min(N, V - 1) if hard else N; e = s.spec(N)[0]; e, u = s.spec(N); p = np.exp(-beta*(e - e[0])); can.append(slack2(*moments(s, {N: (u*p)@u.T/p.sum()})))
        if control: continue
        w = gibbs(s, beta, r.normal(0, 1), V if hard else 22); a.append(slack4(*moments(s, w)))
        if not hard: tail = max(tail, np.trace(w[22]))
        e0 = s.E(N); Z = lambda M, b: np.exp(-b*(s.spec(M)[0] - e0)).sum() if len(s.space(M).conf) else 0.
        for b in (beta, 3*beta): alt = sum((-1)**abs(k)*Z(N + k, b)*Z(N - k, b) for k in range(-N, N + 1)); tr.append((Z(N, 2*b) - abs(alt))/Z(N, b)**2)
    if control: return np.array(can)
    report('Theorem 5, 120 thermal states with chemical potential', min(a) > -TOL, 'smallest slack %.1e; weight of the last sector kept %.0e' % (min(a), tail))
    report('trace inequality, 240 cases', min(tr) > -TOL, 'smallest relative slack %.1e' % min(tr))

def ring_system(r, V, q, hard):
    tb = np.tile(np.exp(r.normal(0, .5, q)), V//q); t = np.zeros((V, V))
    for x in range(V): y = (x + 1) % V; t[x, y] = t[y, x] = tb[x]
    return System(t, np.tile(r.normal(0, 1, q), V//q), np.full(V, np.inf) if hard else np.tile(np.exp(r.normal(1.5, 1, q)), V//q)), tb
def ring_scan(integer=False):
    r = np.random.default_rng(4); best = []; bad = 0; n = 0
    for V, q, hard in [(4, 1, 0), (5, 1, 0), (6, 1, 0), (6, 2, 0), (4, 2, 0), (6, 3, 0), (6, 1, 1), (8, 1, 1), (9, 1, 1), (8, 2, 1), (9, 3, 1), (8, 4, 1)]*2:
        s, tb = ring_system(r, V, q, hard)
        if integer: s.U = s.U*8 if not hard else s.U; s.v = 4*s.v
        for N in range(1, (V - 1 if hard else 4 if V > 5 else 5)):
            if (q*N % V == 0) != integer: continue
            c = s.gaps(N)[1]; g = moments_one(s, N); y = sum(tb[x]*g[x, (x + 1) % V] for x in range(V))*4*np.pi**2/V**2; n += 1; bad += c > 4*np.pi**2*tb.max()*N/V**2; best.append(c/y)
            if not integer and s.gaps(N)[0] > y*(1 + 1e-9): bad += 1
    return np.array(best), bad, n
def moments_one(s, N):
    p = s.spec(N)[1][:, 0]; L = [s.space(N).lower(x)@p for x in range(s.V)]; return np.array([[a@b for b in L] for a in L])
def part_D():
    b, bad, n = ring_scan(); report('one dimension, %d cases, rings with 4 to 9 sites: neutral gap below the energy of the twist, charge gap below the bound' % n, bad == 0, 'largest charge gap / energy of the twist %.3f' % b.max())

def tab(name, *v): print('TAB', name, ' '.join('%.6f' % (x + 0.) for x in v))
def ring4(t, d, W):
    T = np.zeros((4, 4)); w = np.zeros((4, 4))
    for x in range(4): y = (x + 1) % 4; T[x, y] = T[y, x] = t; w[x, y] = w[y, x] = W
    T[0, 2] = T[2, 0] = T[1, 3] = T[3, 1] = d; return System(T, np.zeros(4), np.full(4, np.inf), w)
def examples():
    out = {}
    for name, s in (('neighbour', ring4(1, 0, 2)), ('signs', ring4(15, -7, 0))):
        g, G = moments(s, ground(s, 2)); c = covariance(g, G); out[name] = s.gaps(2) + (c[0, 1], g[0, 1]**2, c[0, 2], g[0, 2]**2)
    s = System([[0, 1], [1, 0]], [0, 0], [-3, -3]); g, G = moments(s, ground(s, 2)); out['attraction'] = (covariance(g, G)[0, 1], g[0, 1]**2)
    s = System([[0, 1], [1, 0]], [0, 0], [1, 1]); e, u = s.spec(1); p = np.exp(-np.log(2)*(e - e[0])); g, G = moments(s, {1: (u*p)@u.T/p.sum()}); out['canonical'] = (covariance(g, G)[0, 1], g[0, 1]**2)
    return out
def part_E():
    x = examples(); [tab(k, *v) for k, v in x.items()]
    report('Table 1: each example violates what it should', all(x[k][0] < x[k][1] and abs(x[k][2]) > x[k][3] for k in ('neighbour', 'signs')) and all(abs(x[k][0]) > x[k][1] for k in ('attraction', 'canonical')))
    ok = True
    for V in range(3, 9):
        s = System((np.ones((V, V)) - np.eye(V))/V, np.zeros(V), np.full(V, np.inf))
        for N in range(1, V): n, c = s.gaps(N); ok &= abs(n - 1) < 1e-9 and abs(c - 2/V) < 1e-9
    report('complete graph with 3 to 8 sites, hopping 1/V: neutral gap 1, charge gap 2/V', ok)
    s = System(np.diag(np.ones(7), 1) + np.diag(np.ones(7), -1), np.zeros(8), np.full(8, np.inf)); d = max(abs(s.gaps(N)[0] - s.gaps(N)[1]) for N in range(1, 8)); report('open chain of hard cores, 8 sites: equality in Theorem 2', d < 1e-9)
    ch = scan(300, 9, 'attraction')[4]; print('note  attraction, %d random systems: largest charge gap %.2e, smallest neutral minus charge gap %.2e (observation, nothing proved)' % (len(ch), ch[:, 1].max(), (ch[:, 0] - ch[:, 1]).min()))

def figure():
    r = np.random.default_rng(12); L1 = []; L2 = []
    while len(L2) < 60:
        s, N = random_system(r, ['soft', 'hard', 'mixed'][len(L2) % 3], V=int(r.integers(3, 6)))
        if len(s.space(N + 1).conf) == 0: continue
        n, c = s.gaps(N)
        if n > 5: continue
        g, G = moments(s, ground(s, N)); C = covariance(g, G); x = int(r.integers(0, s.V)); y = (x + 1 + int(r.integers(0, s.V - 1))) % s.V
        if g[x, y]**2 > .5: continue
        L1.append((g[x, y]**2, C[x, y])); L2.append((c, n))
    for name, L in (('left', L1), ('right', L2)): print('FIG', name, ' '.join('%.3f/%.3f' % p for p in L))
def main():
    a = sys.argv[1:]
    if a == ['figure']: figure(); return 0
    if a[:1] == ['control']:
        k = a[1]
        if k == 'canonical': v = part_C(True); n, m = (v < -1e-6).sum(), len(v); txt = 'Theorem 1 violated in %d of %d canonical states' % (n, m)
        elif k == 'integer-filling': b, n, m = ring_scan(True); txt = 'the bound in one dimension violated in %d of %d cases' % (n, m)
        else:
            one, two, *_ = scan(150, 7, k); n = (one < -1e-6).sum(); n2 = (two < -1e-6).sum(); txt = 'Theorem 5 violated in %d of %d, Theorem 2 in %d of %d systems' % (n, len(one), n2, len(two)); n = n if k == 'attraction' or n2 else 0
        print(('REFUSED ' if n else 'NOT REFUSED ') + k + ': ' + txt); return 1 if n else 0
    for f in (part_A, part_B, part_C, part_D, part_E): f()
    print('peak memory below 600 MB:', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss < 6e8*(1 if sys.platform == 'darwin' else 1/1024)); print('RESULT', 'FAIL' if failures else 'PASS', '%d wrong' % len(failures)); return 1 if failures else 0
if __name__ == '__main__': sys.exit(main())
