"""The three sum rules of Theorem 1 against complete spectra: one electron in the ball; two electrons on a line whose pair repulsion has a kink."""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
from scipy.special import eval_genlaguerre, gammaln
from common import test, control, end, peak
def channel(l, n, be, r, wt, V):       # basis r^(l+1) exp(-be r) Laguerre, orthonormal; quadrature broken at the surface of the ball
    k = np.arange(n); al = 2 * l + 2; x = 2 * be * r; c = np.exp(.5 * (gammaln(k + 1) - gammaln(k + al + 1)) + (l + 1.5) * np.log(2 * be))
    P = np.array([eval_genlaguerre(int(i), al, x) for i in k]); Q = np.array([-2 * be * eval_genlaguerre(int(i) - 1, al + 1, x) if i else 0 * x for i in k]); e = np.exp(-be * r)
    B = c[:, None] * r ** (l + 1) * e * P; dB = c[:, None] * e * (((l + 1) * r ** l - be * r ** (l + 1)) * P + r ** (l + 1) * Q)
    H = .5 * (dB * wt) @ dB.T + (B * (wt * (V + l * (l + 1) / (2 * r * r)))) @ B.T; E, U = np.linalg.eigh((H + H.T) / 2); return E, U.T @ B
for rs in (1., 4.):
    R = rs; w2 = rs ** -3.; gx, gw = np.polynomial.legendre.leggauss(40); ed = np.r_[np.linspace(0, R, 12), R + (np.linspace(0, 1, 60)[1:] ** 1.5) * 90]
    r = np.concatenate([(a + b) / 2 + (b - a) / 2 * gx for a, b in zip(ed, ed[1:])]); wt = np.concatenate([(b - a) / 2 * gw for a, b in zip(ed, ed[1:])]); V = np.where(r < R, -(3 * R * R - r * r) / (2 * R ** 3), -1 / r)
    er = []
    for n in (40, 80):
        be = 1.6 / rs ** .5 * (n / 40) ** .5; E0, u0 = channel(0, n, be, r, wt, V); E1, u1 = channel(1, n, be, r, wt, V); d = (u1 * (r * u0[0] * wt)).sum(1) / 3 ** .5; nu = E1 - E0[0]; f = 2 * nu * d * d
        out = r > R; p = u0[0] ** 2 * wt; nn = p[out].sum(); s = (R / r) ** 3; th = (p * (1 + 2 * s * s))[out].sum(); y = nu ** 2 / w2 - 1
        A = (u1 * (np.where(r < R, r / R ** 3, 1 / (r * r)) * u0[0] * wt)).sum(1) / 3 ** .5; low = nu < 10 * w2 ** .5      # A = dV/dz; claim (H-E)^2 z psi = A psi, state by state
        de = abs(nu[low] ** 2 * d[low] - A[low]).max() / abs(A).max(); m = f.sum(), (2 * nu * d * A).sum() / w2 - f.sum(), (2 * nu * A * A).sum() / w2 ** 2 - 2 * (2 * nu * d * A).sum() / w2 + f.sum()
        er.append(1 - m[2] / th); print('ONE r_s %.0f basis %d: total %.6f; mean of y %.6f against -n = %.6f; mean of y^2 %.5f against %.5f; bound 3n = %.4f; largest |nu^2 d - A| for nu < 10 w: %.1e of the largest A' % (rs, n, *m[:2], -nn, m[2], th, 3 * nn, de))
    test('one electron r_s=%.0f' % rs, abs(m[0] - 1) < 1e-4 and abs(m[1] + nn) < 1e-3 and 0 < er[1] < .06 and er[1] < .75 * er[0] and th <= 3 * nn and de < .01, '(y = nu^2/w^2 - 1); missing part of the mean of y^2: %.4f with 40, %.4f with 80 functions' % tuple(er))
    for eta in (.3, .6): test('Chebyshev eta=%.1f' % eta, f[abs(y) >= eta].sum() <= 3 * nn / eta ** 2, 'share outside %.4f, bound %.3f' % (f[abs(y) >= eta].sum(), 3 * nn / eta ** 2))
    control('one electron, w_p/sqrt 2 in place of w_p/sqrt 3', abs((2 * nu * d * A).sum() / (1.5 * w2) - 1 + nn) < 1e-2)
# two electrons on a line, ball potential of charge 2, pair repulsion exp(-|x-y|): moments by applying H to vectors
def pot(x, R): a = np.abs(x); return np.where(a < R, -(3 * R * R - x * x) / R ** 3, -2 / np.maximum(a, R)), np.where(a < R, 2 / R ** 3, -4 / np.maximum(a, R) ** 3)
def line(n, one=False):
    R = 1.5; Lb = 13.; h = 2 * Lb / n; x = (np.arange(n) + .5) * h - Lb; v, v2 = pot(x, R); I = sp.identity(n, format='csr'); T = sp.diags([-.5 / h ** 2, 1 / h ** 2, -.5 / h ** 2], [-1, 0, 1], shape=(n, n), format='csr')
    X, Y = np.meshgrid(x, x, indexing='ij'); H = (sp.kron(T, I) + sp.kron(I, T) + sp.diags((v[:, None] + v[None] + np.exp(-np.abs(X - Y))).ravel())).tocsc(); E, U = sl.eigsh(H, k=1, sigma=-3.6, which='LM', tol=1e-13); u = U[:, 0]; E = E[0]
    D = (X if one else X + Y).ravel() * u; a = H @ D - E * D; b = H @ a - E * a; c = H @ b - E * b; p = (u * u).reshape(n, n); q = p.sum(1) if one else p.sum(1) + p.sum(0)
    return np.array([2 * D @ a, 2 * a @ b, 2 * b @ c, (q * v2).sum(), (q * v2 * v2).sum(), E])
a, b, c = line(104), line(156), line(208); print('TWO grids 104, 156, 208: m1', a[0], b[0], c[0], ' m3', a[1], b[1], c[1], '~', c[3], ' m5', a[2], b[2], c[2], '~', c[4], ' E', c[5])
ra = [(abs(z[1] / z[3] - 1), abs(z[2] / z[4] - 1)) for z in (a, b, c)]
test('two electrons, interacting', abs(c[0] / 2 - 1) < .01 and ra[2][0] < .02 and ra[2][1] < .05 and ra[2][1] < ra[0][1], 'relative errors of third and fifth moment %s' % ' '.join('%.4f/%.4f' % t for t in ra))
o = line(208, True); control('dipole of ONE of the two electrons (the pair force does not drop out)', abs(o[1] / o[3] - 1) < .02 and abs(o[2] / o[4] - 1) < .05, 'errors %.3f/%.3f' % (abs(o[1] / o[3] - 1), abs(o[2] / o[4] - 1)))
end()
