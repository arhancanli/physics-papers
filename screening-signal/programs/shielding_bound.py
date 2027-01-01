"""Numerical test of Theorem 1: 1/m >= 1/m_D + 4/int K rho^2 (units mu0 = H = 1, K = 1/lambda^2 on the superconductor).
Part 1: long cylinders of arbitrary cross-section pattern (holes, grains, layers), discrete London equation.
Part 2: flat discs made of coaxial rings with exact mutual inductances.  Floating point, numpy and scipy."""
import numpy as np, resource, sys
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve
from scipy.ndimage import gaussian_filter
from scipy.special import ellipk, ellipe
from scipy.linalg import solve_triangular
from scipy.optimize import nnls
rng = np.random.default_rng(7)
def peak():
    p = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1e6 if sys.platform == 'darwin' else 1e3)
    if p > 280: sys.exit('memory limit')
    return p
# ---------- part 1: stream function g = b - B on cells; an edge between two cells carries current
n = 44; x = np.arange(n) - (n - 1) / 2; X, Y = np.meshgrid(x, x, indexing='ij'); D = X**2 + Y**2 <= (n / 2)**2
idx = -np.ones((n + 2, n + 2), int); idx[1:-1, 1:-1][D] = np.arange(D.sum()); N = D.sum()
def edges():
    out = []
    for dx, dy in ((1, 0), (0, 1)):
        p = idx[:n + 2 - dx, :n + 2 - dy]; q = idx[dx:, dy:]; i, j = np.nonzero((p >= 0) | (q >= 0))
        out.append((p[i, j], q[i, j], i - 1 - (n - 1) / 2 + dx / 2, j - 1 - (n - 1) / 2 + dy / 2, np.full(len(i), dx)))
    return [np.concatenate(c) for c in zip(*out)]
p, q, ex, ey, isx = edges()
def moment(K, flux=None):
    w = 1 / K; r = []; c = []; v = []
    for a, b in ((p, q), (q, p)):
        k = a >= 0; r.append(a[k]); c.append(a[k]); v.append(w[k]); k = (a >= 0) & (b >= 0); r.append(a[k]); c.append(b[k]); v.append(-w[k])
    A = coo_matrix((np.concatenate(v), (np.concatenate(r), np.concatenate(c))), (N, N)).tocsc() + coo_matrix((np.ones(N), (range(N), range(N))), (N, N)).tocsc()
    return -spsolve(A, -np.ones(N) if flux is None else -1 - flux).sum()
def ratio(K, flux=None):
    cx = (K * isx * ex).sum() / (K * isx).sum(); cy = (K * (1 - isx) * ey).sum() / (K * (1 - isx)).sum()   # best axis
    Q = (K * np.where(isx == 1, ex - cx, ey - cy)**2).sum()
    return (1 / moment(K, flux) - 1 / N) * Q / 4
res = {}; bad6 = 0; tot = 0; viol = 0
rho = np.hypot(ex, ey)
for t in range(360):
    kind = ('shell', 'onion', 'network', 'grains', 'random K', 'full')[t % 6]; lam = np.exp(rng.uniform(np.log(.5), np.log(30)))
    if kind == 'shell': s = rho > n / 2 - rng.uniform(1, 6)
    elif kind == 'onion': s = np.sin(rho * rng.uniform(.5, 2) + rng.uniform(0, 6)) > rng.uniform(-.5, .8)
    elif kind in ('network', 'grains'):
        f = gaussian_filter(rng.normal(size=(n + 2, n + 2)), rng.uniform(1, 3)); v = f[np.clip((ex + n / 2).astype(int), 0, n + 1), np.clip((ey + n / 2).astype(int), 0, n + 1)]
        s = np.abs(v) < np.quantile(np.abs(v), rng.uniform(.1, .5)) if kind == 'network' else v > np.quantile(v, rng.uniform(.5, .9))
    elif kind == 'random K': s = rng.uniform(size=len(p))**rng.uniform(1, 8)
    else: s = np.ones(len(p))
    r = ratio(np.maximum(s * 1.0, 1e-6) / lam**2); res.setdefault(kind, []).append(r); tot += 1; viol += r < 1 - 1e-6; bad6 += r < 1.5
print('part 1: %d long cylinders, %d below the bound; smallest (actual)/(bound) by kind:' % (tot, viol))
print('   ' + ', '.join('%s %.4f' % (k, min(v)) for k, v in res.items()))
print('   control, constant 6 instead of 4: violated %d times' % bad6)
K = np.maximum((rho > n / 2 - 2) * 1.0, 1e-6) / 5**2; fl = np.zeros(N); fl[idx[1 + n // 2, 1 + n // 2]] = .5 * N
print('   control, shell with trapped flux against the field: ratio %.3f (flux-free %.3f)' % (ratio(K, fl), ratio(K)))
# ---------- part 2: disc of radius 90 and thickness 20 (micrometres)
def rings(nr, nz, R=90., T=20.):
    h = R / nr; hz = T / nz; r = (np.arange(nr) + .5) * h; z = (np.arange(nz) + .5) * hz
    r, z = [u.ravel() for u in np.meshgrid(r, z, indexing='ij')]; M = np.empty((len(r),) * 2)
    eps = .2235 * (h + hz)                                  # mean distance inside one cell; the softened kernel stays positive definite
    for i in range(len(r)):
        k2 = 4 * r[i] * r / ((r[i] + r)**2 + (z[i] - z)**2 + eps**2); k = np.sqrt(k2)
        M[i] = np.sqrt(r[i] * r) * ((2 / k - k) * ellipk(k2) - 2 / k * ellipe(k2))
    return r, h * hz, M, np.pi * r**2
V = np.pi * 90**2 * 20; e = np.sqrt(1 - (1 / 9)**2); Nz = (1 - np.sqrt(1 - e * e) / e * np.arcsin(e)) / e**2; print('part 2: disc 180 x 20, N of the ellipsoid with the same axes %.4f' % Nz)
md = []
for nr, nz in ((18, 4), (36, 8), (72, 16)):
    r, a, M, v = rings(nr, nz); md.append(v @ np.linalg.solve(M, v)); del M
mD = md[2] + (md[2] - md[1]); print('   perfect diamagnet m_D/(VH): grids', ' '.join('%.3f' % (u / V) for u in md), ' extrapolated %.2f' % (mD / V), ' ellipsoid rule 1/(1-N) = %.2f' % (1 / (1 - Nz)))
r, a, M, v = rings(36, 8); mDg = md[1]; ell = 2 * np.pi * r; w3 = 2 * np.pi * r**3 * a; lo = 9; viol = 0; bad6 = 0; G = 288
for t in range(300):
    lam = np.exp(rng.uniform(np.log(1), np.log(60))); zi = np.tile(np.arange(8), 36); ri = np.repeat(np.arange(36), 8); c = t % 4
    if c == 0: s = (ri >= 36 - rng.integers(1, 5)) | ((zi < 1) | (zi > 6)) & (rng.uniform() < .5)
    elif c == 1: s = (zi % rng.integers(2, 5)) == 0
    elif c == 2: s = rng.uniform(size=G) < rng.uniform(.05, .9)
    else: s = rng.uniform(size=G)**4
    s = np.maximum(s * 1.0, 1e-7); m = v @ np.linalg.solve(M + np.diag(lam**2 * ell / (s * a)), v); rr = (1 / m - 1 / mDg) * (w3 @ s) / (4 * lam**2)
    lo = min(lo, rr); viol += rr < 1 - 1e-6; bad6 += rr < 1.5
print('   300 shells, layered and random discs: %d below the bound, smallest ratio %.4f; control constant 6 violated %d times' % (viol, lo, bad6))
print('   best sheet arrangement for the disc, W = int K dV fixed: s = m/m_D and (1/m - 1/m_D) R^2 W/4 (1 = bound attained)')
out = []
for W in np.array([.02, .1, .25, 1., 4., 20.]) * 4 * mDg / 90**2:
    L = np.linalg.cholesky(M + np.outer(ell, ell) / W); I, _ = nnls(L.T, solve_triangular(L, v, lower=True), maxiter=5000); m = v @ I; out.append('%.3f:%.3f' % (m / mDg, (1 / m - 1 / mDg) * 90**2 * W / 4))
print('   ' + '  '.join(out)); print('peak %.0f MB' % peak())
