# tests_3.py: floating-point tests of the lemmas of Sections 4.4 and 5 (negative dependence, energy of a block, doubling, nets of accepting cells, chains of hops,
# link by hops) on small systems by exact diagonalisation and on small grids. Tests, no part of the proof; they do not test the chain over many scales.
# For the links the maximum is taken over ALL vectors v (eigenvalues); the factor v of the exchanges and the threshold of the stations are free numbers there.
# usage: python3 -I tests_3.py            all statements: no violation may be found (a few seconds)
#        python3 -I tests_3.py control    false variants: every one of them must be refuted
import sys, itertools, math
import numpy as np
rng = np.random.default_rng(5); CONTROL = len(sys.argv) > 1 and sys.argv[1] == 'control'; results = []
def report(text, good): results.append(bool(good)); print(text, 'ok' if good else 'VIOLATED', flush=True)

def ground_state(N, bonds, D, mu, lam):
    d = 1 << N; H = np.zeros((d, d)); s = np.arange(d)
    for x in range(N): H[s ^ (1 << x), s] -= lam; H[s, s] -= mu*((s >> x) & 1)
    for x, y in bonds:
        a = (s >> x) & 1; b = (s >> y) & 1; H[s, s] += 2*D*(a-.5)*(b-.5); q = s[a != b]; H[q ^ (1 << x) ^ (1 << y), q] -= 1
    w, U = np.linalg.eigh(H); return H, w[0], np.abs(U[:, 0])
def circulant(n, steps): return sorted({(min(x, (x+a) % n), max(x, (x+a) % n)) for x in range(n) for a in steps if (x+a) % n != x})

# ---- Lemma 4.6 (negative dependence) and Lemma 4.7 (energy of a block)
def block_lemmas(D, with_t=True):
    dep = 9.; room = 9.; count = 0
    for N, steps in ((6, (1,)), (8, (1,)), (8, (1, 2)), (8, (1, 3)), (7, (1, 2, 3)), (6, (1, 2))):
        bonds = circulant(N, steps); z = 2*len(bonds)/N
        for zeta0 in (0, .3, .7, .95):
            for lam in (.02*z, .1*z, .5*z):
                H, E, p = ground_state(N, bonds, D, 2*z*zeta0, lam); s = np.arange(1 << N); count += 1
                for x, y in itertools.combinations(range(N), 2):
                    q = s[((s >> x) & 1 == 0) & ((s >> y) & 1 == 0)]; X, Y = 1 << x, 1 << y; dep = min(dep, (p[q | X]*p[q | Y]/(p[q | X | Y]*p[q])).min()-1)
                if D != 1: continue
                sign = 1-2*((s[:, None] >> np.arange(N)) & 1); Yv = np.array([p[s ^ (1 << x)]*sign[:, x] for x in range(N)]); m = (p[s ^ 1]*p).sum(); zeta = -(sign[:, 0]*p*p).sum(); C = Yv@Yv.T
                tt = np.mean([C[a, b] for a, b in bonds if a == 0]+[C[a, b] for a, b in bonds if a == 0]); eps = math.sqrt(1.5*tt)+(lam/z)*zeta0/math.sqrt(1-zeta0**2)
                for k in range(1, N+1):
                    for T in itertools.combinations(range(N), k):
                        if rng.random() > .3: continue
                        f = np.zeros(N); f[list(T)] = 1/k; u = f@Yv; energy = u@(H@u)-E*(u@u); inside = sum(2 for a, b in bonds if a in T and b in T)/k
                        e = 1+inside/z+2*eps*abs(zeta)+(4*tt if with_t else -.5)+2*lam/z; room = min(room, (z/k*e-energy)/(z/k))
    return dep, room, count

# ---- Lemma 5.1 (doubling): the flow of the proof, written out
def doubling(N, wide):
    n2 = 2*N; J = {}; h = N//2; span = lambda st, i: range(0, n2) if i < st else range(h, h+N)
    for st in range(3):
        oth = [i for i in range(3) if i != st]; LL = [span(st, i) for i in oth]; mass = 1/(len(LL[0])*len(LL[1]))
        def kern(rg, a, b):
            if not wide: return float(a == b)
            if abs(a-b) > 1 or b not in rg: return 0.
            return 1/3 if a != b else (1+(a-1 not in rg)+(a+1 not in rg))/3
        for x in range(n2-1):
            j = -((x+1)/n2-min(max(x+1-h, 0), N)/N)*mass
            if abs(j) < 1e-15: continue
            for a in LL[0]:
                for b in LL[1]:
                    for a2 in (a-1, a, a+1):
                        for b2 in (b-1, b, b+1):
                            w = kern(LL[0], a, a2)*kern(LL[1], b, b2)
                            if not w: continue
                            c = [0]*3; e = [0]*3; c[st] = x; e[st] = x+1; c[oth[0]], c[oth[1]], e[oth[0]], e[oth[1]] = a, b, a2, b2; c, e = tuple(c), tuple(e)
                            key, sg = ((c, e), 1) if c < e else ((e, c), -1); J[key] = J.get(key, 0)+sg*j*w
    div = np.zeros((n2,)*3)
    for (c, e), j in J.items(): div[c] += j; div[e] -= j
    q = -np.ones((n2,)*3)/n2**3; q[h:h+N, h:h+N, h:h+N] += 1/N**3
    return np.abs(div-q).max(), sum(j*j for j in J.values())/(7/96*(1+2/N**2)/N*((1/3+4/(9*N))**2 if wide else 1))

# ---- Lemma 5.2 (nets): random nets that just fulfil the hypothesis; every allowed choice of g
def net(r, N, reach):
    A = rng.random((N,)*3) < rng.choice([.0, .05, .15]); box = [(r, r+1, r+1), (r+1, r, r+1), (r+1, r+1, r)]
    order = [(o, a, b, c) for o in range(3) for a in range(N-box[o][0]+1) for b in range(N-box[o][1]+1) for c in range(N-box[o][2]+1)]; rng.shuffle(order)
    for o, a, b, c in order:
        v = A[a:a+box[o][0], b:b+box[o][1], c:c+box[o][2]]
        if not v.any(): v[tuple(rng.integers(s) for s in v.shape)] = True
    P = np.argwhere(A)
    for c in itertools.product(range(r, N-3*r-2), repeat=3):
        for e in range(3):
            c2 = tuple(c[i]+(i == e) for i in range(3)); G = []
            for q in (c, c2): G.append([np.array(q)] if A[q] else [p for p in P if 0 <= p[0]-q[0] <= r-1 and 0 <= p[1]-q[1] <= r and 0 <= p[2]-q[2] <= r])
            if not G[0] or not G[1]: return False
            for x in G[0]:
                for y in G[1]:
                    if np.abs(x-y).max() > reach and not ((np.abs(P-x).max(1) <= reach) & (np.abs(P-y).max(1) <= reach)).any(): return False
    return True

# ---- Lemma 5.3 (chains): h hops, each link once, and the number of tau for a given link and a given configuration
def chain(occ, h):
    """occ: occupied places among 0..h, with 0 occupied and h empty; returns the list of configurations and of links"""
    s = list(occ); out = [tuple(s)]; links = []; end = h
    for q0 in sorted([i for i in range(h+1) if s[i]], reverse=True):
        for q in range(q0, end): s[q], s[q+1] = 0, 1; out.append(tuple(s)); links.append(q)
        end = q0
    return out, links
def chains(h):
    count = {}; good = True
    for tau in itertools.product((0, 1), repeat=h-1):
        out, links = chain((1,)+tau+(0,), h); good = good and out[-1] == (0,)+tau+(1,) and sorted(links) == list(range(h))
        for i, q in enumerate(links): count[q, out[i]] = count.get((q, out[i]), 0)+1
    return good, max(count.values())

# ---- Lemma 5.4(c) and the initial part of start (S4): rows of h+1 cells with M sites; maximum over all vectors
def link(M, h, inside, zeta0, lamz, g, v, power):
    N = M*(h+1); cell = lambda x: x//M; bonds = [(x, y) for x in range(N) for y in range(x+1, N) if cell(y)-cell(x) == 1 or (inside and cell(x) == cell(y))]
    deg = 2*len(bonds)/N; H, E, p = ground_state(N, bonds, 1, 2*deg*zeta0, lamz*deg); d = 1 << N; energy = p[:, None]*(H-E*np.eye(d))*p[None, :]; A = np.zeros((d, d)); A4 = np.zeros((d, d)); used = 0
    for tau in range(d):
        ex = [x for x in range(M) if not tau >> x & 1]; ey = [y for y in range(N-M, N) if not tau >> y & 1]
        if not ex or not ey: continue
        rho = {x: p[tau | 1 << x]/p[tau] for x in ex+ey}
        if max(rho[x] for x in ex) < g or max(rho[y] for y in ey) < g: continue
        good = True
        for x in ex:
            for y in ey:
                for o in itertools.product(*[range(M*i, M*i+M) for i in range(1, h)]):
                    st = (x,)+o+(y,); out, links = chain([1]+[tau >> q & 1 for q in o]+[0], h); rest = tau & ~sum(1 << q for q in st)
                    P = [p[rest | sum(1 << st[i] for i in range(h+1) if c[i])] for c in out]; ratio = [P[i+1]/P[i] for i in range(h)]
                    if (rho[y] >= g and max(ratio) > v) or (rho[x] >= g and min(ratio) < 1/v): good = False
        if not good: continue
        used += 1; U = np.zeros(d); a = np.zeros(d); Ga = sum(rho[x] for x in ex if rho[x] >= g); Gh = sum(rho[y] for y in ey if rho[y] >= g)
        for y in ey:
            if rho[y] >= g: U[tau | 1 << y] += rho[y]/Gh
        for x in ex:
            if rho[x] >= g: a[tau | 1 << x] += rho[x]/Ga
            b = -U; b[tau | 1 << x] += 1; i = np.nonzero(b)[0]; A4[np.ix_(i, i)] += p[tau]**2*np.outer(b[i], b[i])*Gh
        a -= U; i = np.nonzero(a)[0]; A[np.ix_(i, i)] += p[tau]**2*np.outer(a[i], a[i])*Ga*Gh
    if not used: return None
    ew, V = np.linalg.eigh(energy); k = ew > 1e-13*ew[-1]; B = V[:, k]/np.sqrt(ew[k])
    return np.linalg.eigvalsh(B.T@A@B)[-1]/(h**3*v**power(h)), np.linalg.eigvalsh(B.T@A4@B)[-1]/(h**3*v**(2*h-1)/g)
def links(power, shapes, vs=(1., 1.2, 2., 8.)):
    w1 = w4 = 0; n = 0
    for M, h, ins in shapes:
        for zeta0 in (0, .5, .9):
            for lamz in (.05, .5):
                for g in (.05, .3, .8):
                    for v in vs:
                        q = link(M, h, ins, zeta0, lamz, g, v, power)
                        if q: n += 1; w1 = max(w1, q[0]); w4 = max(w4, q[1])
    return w1, w4, n

if not CONTROL:
    dep, room, n = block_lemmas(1); report('Lemma 4.6: smallest rho_x rho_y/psi-quotient minus 1 is %.1e (%d systems);' % (dep, n), dep > -1e-9); report('Lemma 4.7: smallest relative room %.3f;' % room, room >= 0)
    for N, w in ((2, 0), (2, 1), (4, 0), (4, 1), (8, 0)): er, en = doubling(N, w); report('Lemma 5.1 N = %d, %s: divergence exact up to %.0e, energy/bound %.4f;' % (N, '26 neighbours' if w else 'faces', er, en), er < 1e-12 and en <= 1+1e-12)
    for r, N, t in ((1, 9, 40), (2, 13, 6), (3, 16, 1)): report('Lemma 5.2 r = %d, %d random nets, every choice of g;' % (r, t), all(net(r, N, r) for _ in range(t)))
    for h in range(1, 11): good, c = chains(h); report('Lemma 5.3 h = %d: each link once, at most %d configurations tau (allowed %d);' % (h, c, h*h), good and c <= h*h)
    w1, w4, n = links(lambda h: h-1, ((1, 2, 0), (1, 3, 0), (1, 4, 0), (1, 5, 0), (1, 6, 0), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 1, 1)))
    report('Lemma 5.4(c) and (S4), %d cases with good tau, maximum over all vectors: left/right at most %.4f and %.4f;' % (n, w1, w4), w1 <= 1 and w4 <= 1)
    print('RESULT PASS' if all(results) else 'RESULT VIOLATION')
else:
    dep, _, n = block_lemmas(1.6); report('FALSE negative dependence at D = 1.6: smallest value %.3f;' % dep, dep > -1e-9)
    _, room, n = block_lemmas(1, False); report('FALSE energy of a block with -1/2 in place of 4t: smallest room %.3f;' % room, room >= 0)
    er, en = doubling(4, 1); report('FALSE doubling with (1/3)^2 in place of (1/3+4/(9N))^2: energy/bound %.3f;' % (en*(1/3+1/9)**2*9), en*(1/3+1/9)**2*9 <= 1)
    report('FALSE nets with reach r-1 for r = 2;', all(net(2, 13, 1) for _ in range(2)))
    good, c = chains(8); report('FALSE at most h configurations tau for h = 8: found %d;' % c, c <= 8)
    w1, w4, n = links(lambda h: -3*math.log(h)/math.log(9), ((1, 2, 0), (1, 3, 0), (1, 4, 0), (2, 2, 0)), (9.,)); report('FALSE link by hops with the constant 1 in place of h^3 v^(h-1): left/right %.2f;' % w1, w1 <= 1)
    print('RESULT CONTROLS REFUTED' if not any(results) else 'RESULT CONTROL SURVIVED (WRONG)')
