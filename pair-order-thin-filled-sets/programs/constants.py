# Size of the constants of Lemma 1 and Theorem 1 for the d-wave state of the copper oxides, infinite lattice, t = 1.
# Double precision on grids, not rigorous. xi = -2(cos p1 + cos p2) - 4 t2 cos p1 cos p2 - mu, Delta_p = D (cos p1 - cos p2).
import numpy as np, resource, sys
def X2u(xi, D): E = np.hypot(xi, D); s = E + abs(xi); r = np.where(xi < 0, s / np.maximum(abs(D), 1e-30), abs(D) / s); return r * r, 1 / np.sqrt(1 + r * r)
def run(D0, t2, mu, n):
    xi = lambda a, b: -2 * (np.cos(a) + np.cos(b)) - 4 * t2 * np.cos(a) * np.cos(b) - mu
    M = 300; p = 2 * np.pi * np.arange(M) / M; A, B = np.meshgrid(p, p); U = X2u(xi(A, B), D0 * (np.cos(A) - np.cos(B)))[1]
    best = (np.inf,)
    for e in np.geomspace(.01, .8, 60):   # differences of {u < e}, distance = sum of the two components
        au = np.fft.irfft2(abs(np.fft.rfft2((U < e).astype(float))) ** 2, s=(M, M)) > .5
        q1, q2 = np.nonzero(au); q1 = q1 * 2 * np.pi / M - np.pi; q2 = q2 * 2 * np.pi / M - np.pi   # relative to (pi, pi)
        wrap = lambda x: abs((x + np.pi) % (2 * np.pi) - np.pi)
        for a in np.linspace(0, 2, 11):   # centre (pi, pi - a)
            r = (wrap(q1) + wrap(q2 + a)).min() - 4 * np.pi / M
            if r > 0: K = 8 * np.pi ** 2 / r ** 2; best = min(best, (4 * K * K / e ** 2, e, r, K, a))
    C, e, r, K, a0 = best
    # p = (s + t, s - t); geometric grids towards the crossings of the node lines
    x = np.geomspace(1e-13, np.pi / 2, 420); m = np.sqrt(x[1:] * x[:-1]); w = np.diff(x); S = np.concatenate([m, np.pi - m, np.pi + m, 2 * np.pi - m]); wS = np.tile(w, 4); T = np.concatenate([m, np.pi - m]); wT = np.tile(w, 2)
    s, t = np.meshgrid(S, T, indexing='ij'); g, u = X2u(xi(s + t, s - t), 2 * D0 * np.sin(s) * np.sin(t)); q = (2 * np.outer(wS, wT) / (4 * np.pi ** 2)).ravel()
    o = np.argsort(u.ravel()); u = u.ravel()[o]; q = q[o]; g = g.ravel()[o]; c = np.cumsum(q); h = np.cumsum((g * q)[::-1])[::-1]
    # control with a plain grid at a coarse cut
    k = 2 * np.pi * np.arange(2000) / 2000; c1 = h1 = 0
    for off in (np.pi / 2000,):
        for a in k: G, W = X2u(xi(a, k + off), D0 * (np.cos(a) - np.cos(k + off))); c1 += (W < .05).sum() / 4e6; h1 += G[W >= .05].sum() / 4e6
    l = int(np.searchsorted(u, .05)); ctl = (c[l - 1] / c1, h[l] / h1)
    f = np.maximum(0, n - 2 * c - np.sqrt(2 * c * C * (2 - n))) ** 2 / (4 * h); j = int(np.argmax(f)); return C, e, r, K, a0, u[j], c[j], f[j], c[-1], ctl
bad = 0
for D0, t2, mu, n in ((1., -.3, -.834, .875), (.3, -.3, -.893, .875), (1., -.3, -1.217, .75), (1., -.3, 1.5, .875)):
    C, e, r, K, a0, cut, sh, f, tot, ctl = run(D0, t2, mu, n); bad |= not (f > 0 and abs(tot - 1) < 1e-3 and max(abs(ctl[0] - 1), abs(ctl[1] - 1)) < .03)
    print(f'D {D0} t2 {t2} mu {mu} density {n}: |kappa|_1 {K:.0f} (e {e:.2f}, free diamond radius {r:.2f} around (pi, pi - {a0:.1f})), C {C:.1e}, cut u >= {cut:.1e}, share {sh:.1e}, largest eigenvalue/V at least {f:.1e}; plain grid at u = 0.05: ratios {ctl[0]:.4f} {ctl[1]:.4f}')
print('ok' if not bad else 'FAILED', f'peak {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1 << 20):.0f} MB'); sys.exit(bad)
