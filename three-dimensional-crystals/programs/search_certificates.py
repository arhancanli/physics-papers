"""Floating point, no part of any proof: finds the coefficients of a certificate by a second-order cone program on a grid (needs cvxpy).
usage: search_certificates.py bound planar|layers KAPPA T EPS S            the largest constant c on the grid
       search_certificates.py make  planar|layers KAPPA T EPS S C OUT.json  a certificate for the constant C, coefficients rounded to multiples of 1e-6"""
import sys, json, numpy as np, cvxpy as cp
from fractions import Fraction as Fr
def basis(U, P, i, j, k, e): q = P * P; W = 1 + e * (U * U + q); v = U ** i * q ** j / W ** k; return v, (i * U ** (i - 1) if i else 0) * q ** j / W ** k - 2 * k * e * U * v / W, j * v - k * e * q * v / W
def grid(n):
    L = [np.meshgrid(u, p, indexing='ij') for u, p in ((np.linspace(-1.9, 2.9, int(64 * n)), np.linspace(0, 2.5, int(34 * n))), (np.linspace(-.4, .4, int(17 * n)), np.linspace(0, .4, int(9 * n))), (np.linspace(-6, 7, 40), np.concatenate([np.linspace(0, 6, 16), 6 * 1.5 ** np.arange(1, 12)])))]
    return np.hstack([np.array([a.ravel(), b.ravel()]) for a, b in L])
def solve(planar, kap, t, eps, sc, c=None, n=.9, k=3, extra=np.zeros((2, 0))):
    e = eps * sc * sc; bs = [(i, j) for j in range(k) for i in range(2 * k) if i + 2 * j <= 2 * k - 1]; U, P = np.hstack([grid(n), extra]); u = U * sc; q = (P * sc) ** 2; f0, fu, fq = (np.array([basis(U, P, i, j, k, e)[m] for i, j in bs]).T for m in range(3)); fu = fu / sc
    a = cp.Variable(len(bs)); mu = cp.Variable(); f = t / 2 * u ** 2 - u ** 3 / 6 + u ** 4 / 24; g = .05 * (u * u + q); es = .3 if planar else 5.; w = 1 / (1 + abs(f) / es + 3 * g / (g + es)); sw = np.sqrt(w); m = 0 if c is None else cp.Variable(); cc = cp.Variable() if c is None else c
    R = kap * u * u / 2 + f + mu * u - cc + cp.multiply(q, fu @ a); b = s0 = None
    if not planar: x = kap * u + (f0 + 2 * fq) @ a; s = cp.multiply(w, R) - m; cons = [cp.SOC(s + 1, cp.vstack([2 * cp.multiply(sw / np.sqrt(2 * kap), x), s - 1]), axis=0)]
    else:
        b = cp.Variable(len(bs)); s0 = cp.Variable(); sg = s0 + (f0 + fq) @ b; h = cp.multiply(q / 2, fu @ b); x = kap * u + (f0 + fq) @ a + h; y = fq @ a - h; r1 = cp.Variable(len(u)); r2 = cp.Variable(len(u)); A = 2 * (1 + sg / kap); B = -2 * sg / kap
        cons = [cp.multiply(w, R) >= r1 + r2 + m, sg <= -kap / 500, sg >= -.998 * kap, cp.SOC(A + r1, cp.vstack([2 * cp.multiply(sw / np.sqrt(kap), x), A - r1]), axis=0), cp.SOC(B + r2, cp.vstack([2 * cp.multiply(sw / np.sqrt(kap), y), B - r2]), axis=0)]
    ob = cc if c is None else m; p = cp.Problem(cp.Maximize(ob - 1e-7 * (cp.norm(a) + (cp.norm(b) if planar else 0))), cons); p.solve(solver=cp.CLARABEL); return p.status, float(ob.value), dict(mu=float(mu.value), s0=float(s0.value) if planar else None, a=a.value, b=b.value if planar else None, basis=bs)
if __name__ == '__main__':
    what, fam, *num = sys.argv[1:7]; k, t, ep, sc = (float(Fr(x)) for x in num); pl = fam == 'planar'
    if what == 'bound': st, v, r = solve(pl, k, t, ep, sc); print('largest constant on the grid, %s, kappa %s t %s: %.4f (%s)' % (fam, num[0], num[1], v, st)); print('RESULT search_certificates done OK')
    else:
        c, out = sys.argv[7:9]; st, v, r = solve(pl, k, t, ep, sc, float(Fr(c))); q = lambda x: str(Fr(round(x * 10 ** 6), 10 ** 6)); print('margin on the grid', v, st)
        json.dump(dict(kappa=num[0], t=num[1], c=c, mu=q(r['mu']), k=3, eps=num[2], s=num[3], basis=r['basis'], a=[q(x) for x in r['a']], s0=q(r['s0']) if pl else None, b=[q(x) for x in r['b']] if pl else None), open(out, 'w'))
