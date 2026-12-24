"""Coulomb energy of the lump of Lemma 4.4: charges +1 at x1 = 0,-2,..,-2(R-1), charges -1 at x1 = 1,3,..,2R-1,
for every (x2,x3) in [1,R]^2.  nu = 2R^3 charges, d = R^2(2R^2-R) steps to make it.

Method 1: infinite lattice.  V = int_0^inf (heat kernel) dt, and the lump is a product, so that
          q = (1/2) int_0^inf S(t) B(t)^2 dt with one-dimensional sums S and B of p_t(k) = exp(-2t) I_k(2t).
Method 2: Fourier transform on a torus of side N (with a small error from the periodic images).
Prints the table and the slopes of the figure and checks the lower bound q >= R^5/10000 of the paper.
Floating point; the bound itself is proved in the paper."""
import numpy as np
from scipy.special import ive

x, w = np.polynomial.legendre.leggauss(40)
edges = np.concatenate([[0.0], 2.0 ** np.arange(-6, 46)])
T = np.concatenate([(b - a) / 2 * x + (a + b) / 2 for a, b in zip(edges[:-1], edges[1:])])
Wt = np.concatenate([(b - a) / 2 * w for a, b in zip(edges[:-1], edges[1:])])

def kernel(kmax):
    """p_t(k), k = 0..kmax, for all nodes t (ive for moderate t, Gaussian with first correction for huge t)"""
    p = np.zeros((kmax + 1, len(T)))
    for k in range(kmax + 1):
        z = 2 * T; small = z < 1e7
        p[k, small] = ive(k, z[small]); y = z[~small]
        p[k, ~small] = np.exp(-(k * k - .25) / (2 * y)) / np.sqrt(2 * np.pi * y)
    return p

def lump(R):
    s = np.zeros(4 * R - 2); off = 2 * (R - 1)
    s[off - 2 * np.arange(R)] = 1; s[off + 2 * np.arange(R) + 1] = -1
    p = kernel(4 * R)
    c = np.correlate(s, s, "full")[len(s) - 1:]                     # number of pairs at distance k, with signs
    S = c[0] * p[0] + 2 * sum(c[k] * p[k] for k in range(1, len(c)))
    B = R * p[0] + 2 * sum((R - k) * p[k] for k in range(1, R))
    return .5 * np.sum(Wt * S * B ** 2)

def torus(R, N):
    r = np.zeros((N,) * 3)
    for i in range(R): r[(-2 * i) % N, 1:R + 1, 1:R + 1] = 1; r[2 * i + 1, 1:R + 1, 1:R + 1] = -1
    k = 2 - 2 * np.cos(2 * np.pi * np.arange(N) / N)
    L = k[:, None, None] + k[None, :, None] + k[None, None, :N // 2 + 1]; L[0, 0, 0] = 1
    f = np.fft.rfftn(r) / L; f[0, 0, 0] = 0
    return .5 * np.sum(r * np.fft.irfftn(f, s=(N,) * 3, axes=(0, 1, 2)))

ok = True
print("   R        d       nu    q/nu (method 1)  q/(nu sqrt d)   zero of M+e^2 q/nu     method 2 (N=96)")
for R in (1, 2, 3, 4, 6, 8, 12, 16, 32, 64):
    q = lump(R); nu = 2 * R ** 3; d = R * R * (2 * R * R - R); ok &= q >= R ** 5 / 1e4
    t = ""
    if R <= 8: v = torus(R, 96); t = "%.5f" % (v / nu); ok &= abs(v / q - 1) < .02
    print("%4d %8d %8d %14.5f %15.5f %17.4f M   %s" % (R, d, nu, q / nu, q / nu / d ** .5, -nu / q, t))
print("smallest lump: q/nu = 1/12 up to %.1e" % abs(lump(1) / 2 - 1 / 12)); ok &= abs(lump(1) / 2 - 1 / 12) < 1e-8
print("RESULT lump", "passed" if ok else "FAILED")
