"""A ladder and a ring of 12 sites, V = 0, half filling: exact charge gap and bounds from one
imaginary time T.  old: (2/T) log 1/(4 B- B+); rows: (1/T) log 1/(g- g+) with row sums; norm: with largest eigenvalues;
upper: (1/T) log (|g| |g'|)/(|G-| |G+|).
Also sum_k n_k^2 / N for uniform rings."""
import numpy as np, math, sys
sys.dont_write_bytecode = True
def sect(L, n): return [s for s in range(1 << L) if bin(s).count('1') == n]
def ham(C, L, t, u):
    I = {c: i for i, c in enumerate(C)}; H = np.zeros((len(C),) * 2)
    for i, c in enumerate(C):
        H[i, i] = sum(u[x] for x in range(L) if c >> x & 1)
        for (a, b), v in t.items():
            if (c >> a & 1) != (c >> b & 1): H[I[c ^ (1 << a) ^ (1 << b)], i] -= v
    return H
def solve(L, t, u, n):
    out = {}
    for k in (n - 1, n, n + 1): C = sect(L, k); w, U = np.linalg.eigh(ham(C, L, t, u)); out[k] = (C, w, U)
    C, w, U = out[n]; f = abs(U[:, 0]); E = w[0]; r = []
    for k, sg in ((n - 1, 1), (n + 1, 0)):
        D, wk, Uk = out[k]; I = {c: i for i, c in enumerate(D)}; R = np.zeros((L, len(D)))
        for i, c in enumerate(C):
            for x in range(L):
                if (c >> x & 1) == sg: R[x, I[c ^ (1 << x)]] = f[i]
        A = R @ Uk; r.append((A, wk - E))
    return r, out[n + 1][1][0] + out[n - 1][1][0] - 2 * E
G = lambda r, T: (r[0] * np.exp(-T * r[1])) @ r[0].T
lad = {}
for i in range(6): lad[(2 * i, 2 * i + 1)] = 2.; lad[tuple(sorted((2 * i, (2 * i + 2) % 12)))] = 1.; lad[tuple(sorted((2 * i + 1, (2 * i + 3) % 12)))] = 1.
ring = {tuple(sorted((i, (i + 1) % 12))): 1. for i in range(12)}
for name, t, u in (('ladder, rungs 2t, no site energies', lad, np.zeros(12)), ('ring, site energies +-1.5t', ring, 1.5 * (-1.) ** np.arange(12))):
    r, D = solve(12, t, u, 6); n = np.diag(G(r[0], 0.)); print('%s: gap %.4f, sum rules %.4f %.4f' % (name, D, (r[0][0][:, 0] ** 2).sum(), (r[1][0][:, 0] ** 2).sum()))
    for T in (1., 2., 4., 8., 16.):
        a, b = G(r[0], T), G(r[1], T); Bm = np.sqrt(n * a).sum(1).max(); Bp = np.sqrt((1 - n) * b).sum(1).max()
        old = -2 / T * math.log(4 * Bm * Bp); row = -math.log(a.sum(1).max() * b.sum(1).max()) / T; nor = -math.log(np.linalg.eigvalsh(a)[-1] * np.linalg.eigvalsh(b)[-1]) / T
        up = nor + math.log(np.linalg.eigvalsh(G(r[0], 0.))[-1] * np.linalg.eigvalsh(G(r[1], 0.))[-1]) / T; assert up > D - 1e-9
        print('  T=%4.0f  old %8.4f  rows %8.4f  norm %8.4f  upper %8.4f' % (T, old, row, nor, up)); assert old < D and row < D + 1e-9 and nor < D + 1e-9 and nor >= row - 1e-9
for L in (4, 6, 8, 10, 12):
    r, D = solve(L, {tuple(sorted((i, (i + 1) % L))): 1. for i in range(L)}, np.zeros(L), L // 2); g = G(r[0], 0.)
    print('ring L=%2d N=%d: sum n_k^2/N = %.4f, largest n_k %.4f, sum rule %.4f' % (L, L // 2, np.trace(g @ g) / (L // 2), np.linalg.eigvalsh(g)[-1], (r[0][0][:, 0] ** 2).sum()))
print('DONE')
