"""Part 7. The model without symmetry of Theorem 1.4: pairs are created only as (+ at x, - at x+e1), amplitude b, w = 1/|x|, w(0) = 2.
(a) the sum over the box of w(z-y) - w(z-y-e1), z in the middle of the left face, for boxes L x L: it grows like 2 log L;
(b) exact ground state on 3x1, 4x1, 3x2, 4x2: n_y (partial sums of the charge along a row) is never negative on the reachable
    configurations and at least 1 if the bond carries a pair; <n_y> >= P(pair on the bond); the potential at the face from the
    charges equals the sum of <n_y> times the bracket.
Option --control: pairs of both orientations; the mean potential at the face must then vanish, so the check in (b) fails."""
import sys, math, itertools
import numpy as np
control = "--control" in sys.argv; ok = True; old = None
for L in (16, 64, 256, 1024, 4096):
    k = np.abs(np.arange(L) - L // 2).astype(float); near = np.where(k == 0, 2.0, 1 / np.where(k == 0, 1, k)); s = float((near - 1 / np.hypot(k, L - 1)).sum())
    print(f"L={L:5d}  sum of the bracket {s:8.4f}" + ("" if old is None else f"  increase per factor e: {(s-old)/math.log(4):.3f}"))
    if old is not None: ok &= abs((s - old) / math.log(4) - 2) < .2
    old = s
def ground(Lx, Ly, b, lam):
    pts = [(x, y) for x in range(Lx) for y in range(Ly)]; ix = {p: i for i, p in enumerate(pts)}; n = len(pts)
    bonds = [(ix[(x, y)], ix[(x + 1, y)]) for x in range(Lx - 1) for y in range(Ly)]
    W = np.array([[2.0 if p == q else 1 / math.dist(p, q) for q in pts] for p in pts]); start = (0,) * n; idx = {start: 0}; queue = [start]; links = []
    for c in queue:                                   # configurations that can be reached from the vacuum
        for i, j in bonds:
            for s in ((1, -1) if control else (1,)):
                if c[i] == c[j] == 0:
                    e = list(c); e[i], e[j] = s, -s; e = tuple(e)
                    if e not in idx: idx[e] = len(queue); queue.append(e)
                    links.append((idx[c], idx[e]))
                if c[i] == s and c[j] == -s:
                    e = list(c); e[i] = e[j] = 0; e = tuple(e)
                    if e not in idx: idx[e] = len(queue); queue.append(e)
    C = np.array(queue, float); H = np.diag((C ** 2).sum(1) + .5 * lam * np.einsum("ci,ij,cj->c", C, W, C))
    for a, e in links: H[a, e] -= b; H[e, a] -= b
    p = np.linalg.eigh(H)[1][:, 0] ** 2; return pts, ix, W, C, p
for Lx, Ly in ((3, 1), (4, 1), (3, 2), (4, 2)):
    pts, ix, W, C, p = ground(Lx, Ly, .1, 1.0); G = C.reshape(len(C), Lx, Ly); N = np.cumsum(G, axis=1)
    pair = (G[:, :-1] == 1) & (G[:, 1:] == -1); good = control or (N.min() >= 0 and bool((N[:, :-1][pair] >= 1).all()) and abs(N[:, -1]).max() == 0)
    mean = np.einsum("c,cxy->xy", p, N)[:-1]; P = np.einsum("c,cxy->xy", p, pair.astype(float)); z = ix[(0, Ly // 2)]
    pot = float(p @ (C @ W[z])); alt = sum(mean[x, y] * (W[z, ix[(x, y)]] - W[z, ix[(x + 1, y)]]) for x in range(Lx - 1) for y in range(Ly))
    good = good and abs(pot - alt) < 1e-12 and bool((mean >= P - 1e-14).all()) and pot > 1e-3; ok &= good
    print(f"{Lx}x{Ly}: {len(C)} configurations, smallest <n> {mean.min():.3e}, smallest P(pair) {P.min():.3e}, potential at the face {pot:.6f} = {alt:.6f}: {good}")
print("RESULT part7", "PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
