"""How far tr g^2 (on a ring: sum_k n_k^2) lies above N, and at which temperature it falls below N.
Chains, V = 0, t = 1 (bandwidth 4t), by the determinant formula g_xy = |det (1-2C)[x..y-1; x+1..y]|/2, C = fermion matrix.
A  formula against exact diagonalisation (8 sites, T = 0.6, canonical and grand canonical)
B  ground state of rings at half filling, N odd up to 201: growth with N
C  open chain of 50 sites with random site energies in [-W, W], N = 25
D  temperature T* with tr g^2 = N: open chain of 50 sites, N = 25, 12, 5 (canonical and grand canonical), and 100 sites
E  the same by exact diagonalisation, N = 6 on 12 sites: ring and 4 x 3 torus (canonical)"""
import numpy as np, math, sys, resource
SEC = sys.argv[1] if len(sys.argv) > 1 else "ABCDE"     # sections to run
np.seterr(all="ignore")
rng = np.random.default_rng(5)
def gmat(C, ring=False):
    L = len(C); M = np.eye(L) - 2 * C; g = np.diag(np.diag(C)).astype(C.dtype)
    for x in range(1 if ring else L - 1):
        for y in range(x + 1, L): g[x, y] = g[y, x] = (-1) ** (y - x) * np.linalg.det(M[x:y, x + 1:y + 1]) / 2
    return g
def chain(L, u=None): return -np.eye(L, k=1) - np.eye(L, k=-1) + (0 if u is None else np.diag(u))
def grand(h, N, T):
    w, U = np.linalg.eigh(h); lo, hi = w[0] - 60 * T - 5, w[-1] + 60 * T + 5
    occ = lambda mu: 1 / (1 + np.exp(np.clip((w - mu) / T, -700, 700)))
    for _ in range(200):
        mu = (lo + hi) / 2
        if occ(mu).sum() < N: lo = mu
        else: hi = mu
    g = gmat((U * occ(mu)) @ U.T); return (g * g).sum(), g
def canon(h, N, T):
    """projection on exactly N particles by a discrete Fourier sum over the twist phi"""
    w, U = np.linalg.eigh(h); L = len(w); mu = (w[N - 1] + w[N]) / 2; K = L + 1; num = 0; den = 0
    x = np.exp(-(w - mu) / T)
    for j in range(K // 2 + 1):
        ph = np.exp(2j * np.pi * j / K); m = 1 if j == 0 or 2 * j == K else 2
        lz = np.sum(np.log(np.abs(1 + ph * x))) ; an = np.sum(np.angle(1 + ph * x))
        if j == 0: l0 = lz
        z = np.exp(lz - l0 + 1j * an) * ph ** (-N)
        if abs(z) < 1e-13: continue
        o = ph * x / (1 + ph * x); num = num + m * (z * gmat((U * o) @ U.T)).real; den += m * z.real
    g = num / den; return (g * g).sum(), g
def root(F, N, a, b):
    for _ in range(13):
        m = (a + b) / 2
        if F(m) > N: a = m
        else: b = m
    return (a + b) / 2
if 'A' in SEC:
    L, T = 8, .6; u = rng.uniform(-1, 1, L); h = chain(L, u); H = np.zeros((256, 256)); cnt = np.array([bin(s).count('1') for s in range(256)])
    for s in range(256):
        H[s, s] = sum(u[x] for x in range(L) if s >> x & 1)
        for x in range(L - 1):
            if (s >> x & 1) != (s >> (x + 1) & 1): H[s ^ (3 << x), s] = -1
    w, V = np.linalg.eigh(H); R = (V * np.exp(-w / T)) @ V.T; R3 = R * (cnt == 3)[:, None] * (cnt == 3)[None, :]
    def ed(R):
        g = np.zeros((L, L))
        for s in range(256):
            for y in range(L):
                if s >> y & 1:
                    for x in range(L):
                        r = s ^ (1 << y)
                        if not r >> x & 1: g[x, y] += R[s, r | 1 << x]
        return g / np.trace(R)
    e1 = abs(ed(R3) - canon(h, 3, T)[1]).max(); g0 = ed(R); w1, U1 = np.linalg.eigh(h); e2 = abs(g0 - gmat((U1 / (1 + np.exp(w1 / T))) @ U1.T)).max()
    print('A  determinant formula against exact diagonalisation: canonical %.1e, grand canonical %.1e' % (e1, e2)); assert max(e1, e2) < 1e-10
if 'B' in SEC:
    pts = []
    for N in (1, 3, 5, 13, 25, 51, 101, 201):
        L = 2 * N; k = 2 * np.pi * np.arange(-(N // 2), N // 2 + 1) / L; d = np.subtract.outer(np.arange(L), np.arange(L)); C = (np.cos(np.multiply.outer(np.arange(L), k)).sum(-1) / L)[abs(d)]
        row = gmat(C, ring=True)[0]; q = L * (row * row).sum() / N; n0 = row.sum(); pts.append((math.log(N), q)); print('B  ring N = %3d, L = %3d: sum n_k^2 / N = %.4f, largest n_k = %.3f = %.3f sqrt(N)' % (N, L, q, n0, n0 / math.sqrt(N)))
    a = np.polyfit(*zip(*pts[-4:]), 1); print('   fit of the last four: sum n_k^2 / N = %.4f log N + %.4f' % tuple(a)); assert abs(a[0] - .346) < .001 and abs(a[1] - .837) < .002
if 'C' in SEC:
    for W in (0, 1, 2, 5, 10, 20):
        v = [grand(chain(50, rng.uniform(-W, W, 50)), 25, 1e-4)[0] / 25 for _ in range(1 if W == 0 else 12)]; print('C  open chain, 50 sites, N = 25, W = %2d t: tr g^2 / N = %.3f (12 samples: %.3f to %.3f)' % (W, np.mean(v), min(v), max(v)), flush=True); assert min(v) > 1 - 1e-9
if 'D' in SEC:
    for L, N in ((50, 25), (50, 12), (50, 5), (100, 50)):
        h = chain(L); tg = root(lambda T: grand(h, N, T)[0], N, .02, 3.); s = 'D  open chain L = %3d, N = %2d: T = 0: tr g^2/N = %.3f; grand canonical T* = %.3f t' % (L, N, grand(h, N, 1e-3)[0] / N, tg)
        assert abs(tg - {25: .471, 12: .244, 5: .053, 50: .477}[N]) < .002
        if L == 50: s += ', canonical T* = %.3f t' % root(lambda T: canon(h, N, T)[0], N, tg * .8, tg * 1.3)
        print(s, flush=True)
    h = chain(50); print('   L = 50, N = 25, tr g^2/N at T/t = .1 .2 .4 .6 .8 1 1.5 2:', ' '.join('%.3f' % (grand(h, 25, T)[0] / 25) for T in (.1, .2, .4, .6, .8, 1, 1.5, 2)))
if 'E' in SEC:
    def cluster(edges, L, N):
        S = [s for s in range(1 << L) if bin(s).count('1') == N]; I = {s: i for i, s in enumerate(S)}; H = np.zeros((len(S),) * 2)
        for x, y in edges:
            for s in S:
                if (s >> x & 1) != (s >> y & 1): H[I[s ^ (1 << x) ^ (1 << y)], I[s]] -= 1
        w, U = np.linalg.eigh(H); pr = [[(I[s], I[s ^ (1 << x) ^ (1 << y)]) for s in S if s >> x & 1 and not s >> y & 1] for x in range(1) for y in range(1, L)]
        def F(T):
            R = (U * np.exp(-(w - w[0]) / T)) @ U.T; z = np.trace(R); return L * ((N / L) ** 2 + sum((sum(R[i, j] for i, j in q) / z) ** 2 for q in pr))
        return F
    for name, ed_ in (('ring of 12', [(i, (i + 1) % 12) for i in range(12)]), ('4 x 3 torus', [(4 * b + a, 4 * b + (a + 1) % 4) for a in range(4) for b in range(3)] + [(4 * b + a, 4 * ((b + 1) % 3) + a) for a in range(4) for b in range(3)])):
        F = cluster(ed_, 12, 6); print('E  %s, N = 6: T = 0: sum n_k^2/N = %.3f, canonical T* = %.3f t' % (name, F(.02) / 6, root(F, 6, .1, 6.)), flush=True); assert F(.02) > 6
print('peak MB %.0f' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1 << 20 if sys.platform == 'darwin' else 1 << 10)))
print('DONE')
