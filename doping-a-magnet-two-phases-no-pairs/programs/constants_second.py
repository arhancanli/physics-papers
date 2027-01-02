# The two energies of constants.py with other variables (floating point, Lanczos): a unit = two spins 1/2 (sigma, tau),
# n_a = sigma_a - tau_a (Pauli matrices / 2), sum_a n_a n_a' = (1/2)[P(s s') + P(t t') - P(s t') - P(t s')], P = exchange of two spins; total S^z = 0.
import sys, resource, numpy as np, scipy.sparse.linalg as sl
def states(m):
    x = np.arange(1 << m, dtype=np.int64); c = np.zeros(len(x), np.int8)
    for k in range(m): c += ((x >> k) & 1).astype(np.int8)
    return x[c == m // 2].astype(np.int32)
def swaps(x, bonds):
    out = []
    for a, b, w in bonds:
        for s, t, sg in ((0, 0, 1), (1, 1, 1), (0, 1, -1), (1, 0, -1)):
            i, j = 2 * a + s, 2 * b + t; d = ((x >> i) ^ (x >> j)) & 1; y = x ^ ((d << i) | (d << j)); out.append((np.searchsorted(x, y).astype(np.int32), .5 * w * sg))
    return out
def top(x, sw, h=0.0, v0=None):
    n = len(x); f = lambda u: sum(w * u[p] for p, w in sw) + h * u
    e, v = sl.eigsh(sl.LinearOperator((n, n), matvec=lambda u: f(u.ravel()), dtype=float), k=1, which="LA", tol=1e-11, v0=v0); return e[0], v[:, 0]
x = states(16); sw = swaps(x, [(a, a ^ (1 << k), 1.) for a in range(8) for k in range(3) if not a >> k & 1])
n3 = sum((((x >> (2 * a)) & 1) - ((x >> (2 * a + 1)) & 1)) for a in range(8)).astype(float); m = .9; v = None
for it in range(40): e, v = top(x, sw, 3 * m * n3, v); m = (v * v) @ n3 / 8
g = (e - 3 * m * 8 * m + 1.5 * 8 * m * m) / 8; x = states(20); ix = lambda c, l: 2 * c + l
b = [(ix(0, l), ix(k, l), .5) for k in range(1, 5) for l in (0, 1)] + [(0, 1, .87)] + [(ix(k, 0), ix(k, 1), .0325) for k in range(1, 5)]
e, v = top(x, swaps(x, b)); print("cubes of 8 units: g >= %.6f ; cluster of 5 columns: g_2 <= %.6f" % (g, e / 2))
good = abs(g - 3.072258) < 2e-6 and abs(e / 2 - 2.847161) < 2e-6
print("ok    agree with constants.py to 2e-6" if good else "FAIL"); print("peak memory %.0f MB" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (2 ** 20 if sys.platform == "darwin" else 2 ** 10)))
print("ALL OK" if good else "FAILED"); sys.exit(0 if good else 1)
