"""Part 5. The bare repulsion |x|^(-1) in two dimensions, without on-site term and without hopping.
(a) energy per site of the checkerboard of charges +1, -1 on L x L boxes: it becomes negative at a coupling that falls to 2/kappa_min = 1.2380.
(b) complete enumeration of all 3^n configurations of small boxes: at coupling 1.2379 the vacuum is the only ground state,
    above the threshold of the box the ground state is degenerate (gap 0).
Option --control: attraction instead of repulsion; the vacuum must then lose already at coupling 1.2379."""
import sys, math, itertools
import numpy as np
control = "--control" in sys.argv; sg = -1.0 if control else 1.0
def corr(L):                                         # sum over x != y in the box of (-1)^(x-y)/|x-y| divided by L^2, from the multiplicities
    x = np.arange(-(L - 1), L); m = (L - np.abs(x)) * np.where(x % 2 == 0, 1.0, -1.0)
    r = np.hypot(x[:, None], x[None, :]); r[L - 1, L - 1] = 1.0
    t = m[:, None] * m[None, :] / r; t[L - 1, L - 1] = 0.0; return float(t.sum()) / L ** 2
th = []
for L in (2, 4, 8, 16, 32, 64, 128, 256, 512, 1024): th.append(-2 / corr(L)); print(f"L={L:5d}  checkerboard energy per site: 1 - {-corr(L)/2:.5f} lam; negative for lam > {th[-1]:.5f}")
ok = all(a > b for a, b in zip(th, th[1:])) and 1.23797 < th[-1] < 1.2415
for Lx, Ly in ((2, 2), (2, 3), (3, 3), (3, 4)):
    pts = np.array(list(itertools.product(range(Lx), range(Ly)))); n = len(pts)
    d = np.hypot(*(pts[:, None, :] - pts[None, :, :]).transpose(2, 0, 1)); W = np.where(d > 0, 1 / np.where(d > 0, d, 1), 0)
    k = min(n, 6); low = np.array(list(itertools.product((0, 1, -1), repeat=k)), float); high = np.array(list(itertools.product((0, 1, -1), repeat=n - k)), float)
    def two_lowest(lam):
        lo = []
        for h in high:
            c = np.hstack([low, np.tile(h, (len(low), 1))]); lo += list(np.partition((c * c).sum(1) + sg * .5 * lam * np.einsum("ci,ij,cj->c", c, W, c), 1)[:2])
        return np.sort(lo)[:2]
    a = two_lowest(1.2379); s = 1.0 if (Lx * Ly) else 0; sign = (-1.0) ** pts.sum(1); lc = -2 * n / float(sign @ W @ sign); b = two_lowest(lc * 1.02)
    print(f"{Lx}x{Ly}: lam=1.2379: two lowest levels {a[0]:.5f} {a[1]:.5f};  checkerboard threshold {lc:.4f}; at 1.02 times this: {b[0]:.5f} {b[1]:.5f}")
    ok &= abs(a[0]) < 1e-12 and a[1] > 1e-3 and b[0] < -1e-6 and b[1] - b[0] < 1e-10
print("RESULT part5", "PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
