"""Program A for Lemma 3.5: upper sums for the lattice integrals of the infrared bound, double precision.   python infrared_float.py [control]
I(s,D) = int (s+g)_+ (1/2) sqrt(K/(1-g)),  K = max((1+D)(1+g), 1-g),  W(s) = int (s+g)_+/(2d(1-g)),  g = mean of cos p_i, mean over (-pi,pi)^d.
Both integrands increase with g, so on each cell of a uniform grid the value at the corner nearest to 0 is the largest.
m2 = 2 [ s/4 + min_{x>=sqrt r} (x^2 - x I) - tau W ]/(1+s),  r = (1/4 - tau log2/d)/(2+D)."""
import sys, numpy as np
CASES = [("a", 2, 0., .35, 0.), ("b", 2, .1, .4, 0.), ("c", 3, 0., .25, 0.), ("d", 3, .1, .3, 0.), ("e", 3, .99, .5, 0.), ("f", 3, .1, .3, .2)]
NEED = dict(a=.032, b=.017, c=.13, d=.115, e=.043, f=.04)
N = {2: 4000, 3: 240}
def sums(d, D, s):
    n = N[d]; h = np.pi / n; c = np.cos(h * np.arange(n)); I = W = 0.; w = h ** d / np.pi ** d
    for i in range(n):                                  # slices in the first coordinate
        g = (c[i] + c) / 2 if d == 2 else (c[i] + c[:, None] + c[None, :]) / 3
        g = g.reshape(-1).copy(); 
        if i == 0: g[0] = -1.                           # cell at the origin is done by hand
        g = g[g > -s]; K = np.maximum((1 + D) * (1 + g), 1 - g); I += (.5 * (s + g) * np.sqrt(K / (1 - g))).sum(); W += ((s + g) / (2 * d * (1 - g))).sum()
    k = (np.sin(h / 2) / (h / 2))                       # 2d(1-g) >= k^2 |p|^2
    r1 = 2 * np.log(1 + 2 ** .5) if d == 2 else 1.21; r2 = None if d == 2 else 1.95
    I0 = .5 * (1 + s) * np.sqrt(2 * (1 + D)) * np.sqrt(2 * d) / k * h ** (d - 1) * r1 / np.pi ** d
    W0 = 0. if d == 2 else (1 + s) / k ** 2 * h * r2 / np.pi ** 3
    return (I * w + I0) * (1 + 1e-9), (W * w + W0) * (1 + 1e-9)
bad = len(sys.argv) > 1
for nm, d, D, s, tau in CASES:
    I, W = sums(d, D, s); I *= 1.1 if bad else 1.; r = (.25 - tau * np.log(2) / d) / (2 + D)
    x = max(r ** .5, I / 2); m2 = 2 * (s / 4 + x * x - x * I - tau * W) / (1 + s); print("case %s: d=%d Delta<=%.2f s=%.2f tau<=%.1f  I<=%.5f W<=%.5f  m2 >= %.5f  need %.3f" % (nm, d, D, s, tau, I, W, m2, NEED[nm]))
    if not m2 - 1e-6 > NEED[nm]: print("REFUSED"); sys.exit(1)
print("RESULT A OK")
