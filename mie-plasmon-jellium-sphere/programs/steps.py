"""Constants and inequalities of Section 3, and the numbers of Section 2. Floating point."""
import numpy as np
from math import pi, sqrt, erf
from common import test, control, end, peak
rng = np.random.default_rng(1908); A = 2 ** (-1 / 3); KAP = .75 * 2 ** (1 / 3)
def K0(rs): return .3 * (9 * pi / 4) ** (2 / 3) / rs ** 2 + 3 / (2 * sqrt(2) * rs ** 1.5) + KAP / rs
def nst(K, rs, N, s0=1.):
    d = 1 - .32763 * s0 ** (1 / 3) * (K * rs) ** (-1 / 3) * N ** (-1 / 9); return 2.72568 * s0 ** (2 / 3) * (K * rs) ** (1 / 3) * N ** (-2 / 9) / d if d > 0 else 1.
def layer(l, K, rs, N, s0=1.):      # Lemma 3.3 divided by N, for one thickness l
    R = rs * N ** (1 / 3); a = A * rs; return (1.5 * s0 * l / R + np.sqrt(2 * s0 * R * R * K / (l * N))) / (1 - a / (4 * l))
def cross(fun, lo=1., hi=60.):      # smallest log10 N with fun(N) < 1
    for _ in range(80):
        m = (lo + hi) / 2; lo, hi = (lo, m) if fun(10 ** m) < 1 else (m, hi)
    return hi
# ---------- constants
for rs in (1., 3.01, 3.93, 20.):
    a = np.linspace(.3, 1.5, 400001) * rs; k = (1 / (2 * a) + a * a / (2 * rs ** 3)).min(); N = 1e9
    l = np.exp(np.linspace(np.log(.3 * rs), np.log(1e3 * rs * N ** (1 / 9)), 400001)); b = layer(l, K0(rs), rs, N).min(); c = nst(K0(rs), rs, N)
    test('constants r_s=%.2f' % rs, abs(k * rs - KAP) < 1e-9 and b <= c * (1 + 1e-5) and c < b * 1.01, 'kappa r_s %.6f, K_0 %.6f, n_* %.6f, best thickness gives %.6f' % (k * rs, K0(rs), c, b))
r = np.linspace(1e-9, 30, 600001); g = np.array([1 / x - erf(x / sqrt(2)) / x for x in r]); I = np.trapezoid(4 * pi * r * r * g, r)
test('integral of 1/r - h', abs(I - 2 * pi / 3 * 3) < 1e-5 and g.min() >= 0, '%.6f = (2 pi/3)<r^2> = %.6f' % (I, 2 * pi))
# ---------- table
print('TABLE r_s log10N radius_nm n_*  share outside |nu^2/w^2-1|<1/2: averaged, one axis')
for rs in (3.01, 3.93):
    for e in (7, 8, 9, 10, 12, 14):
        n = nst(K0(rs), rs, 10. ** e); print('TABLE %.2f %2d %8.0f %.5f %.3f %.3f' % (rs, e, rs * 10 ** (e / 3) * .0529177, n, 12 * n, 36 * n))
def dep(b):                         # depolarisation factors, substitution s = tan^2
    b = np.array(b, float); t = (np.arange(200000) + .5) / 200000 * pi / 2; s = np.tan(t) ** 2; ds = 2 * np.tan(t) / np.cos(t) ** 2 * (pi / 2 / 200000)
    D = np.sqrt((s[:, None] + b ** 2).prod(1)); return np.array([.5 * b.prod() * (ds / ((s + q * q) * D)).sum() for q in b])
def surf(p):                        # surface of the prolate spheroid with aspect ratio p, over that of the ball of equal volume
    a = p ** (-1 / 3); c = p ** (2 / 3); e = sqrt(1 - (a / c) ** 2) if p > 1 else 1e-9; return .5 * (a * a + a * c / e * np.arcsin(e))
print('ROD aspect L_long L_across  nu_long/w  nu_across/w  s_0')
for p in (1, 1.5, 2, 3, 4, 5, 6):
    L = dep([p, 1, 1]); print('ROD %.1f %.5f %.5f %.4f %.4f %.4f' % (p, L[0], L[1], sqrt(3 * L[0]), sqrt(3 * L[1]), surf(p)))
L = dep([4, 1, 1]); test('depolarisation factors', abs(L.sum() - 1) < 1e-5 and abs(L[0] - .0754) < 1e-4, 'sum %.6f' % L.sum())
for rs in (3.01, 3.93):
    k = K0(rs); s0 = surf(4); w2 = rs ** -3.; v = 1.
    def pul(N, th): kk = (sqrt(k) + v / sqrt(2)) ** 2; return (th * th / (2 * w2 ** .5)) * 3 * sqrt(2 * kk * nst(kk, rs, N)) / v / .5 * w2 ** .5
    print('ONSET r_s %.2f log10 N from which the bound is below 1 (window 1/2): averaged %.2f, one axis %.2f; below 1/2 averaged %.2f; rod 4:1:1 along %.2f, across %.2f; kick of speed 1, error below half the amplitude at a quarter period %.1f, at a full period %.1f'
          % (rs, cross(lambda N: 12 * nst(k, rs, N)), cross(lambda N: 36 * nst(k, rs, N)), cross(lambda N: 24 * nst(k, rs, N)), cross(lambda N: 4 * nst(k, rs, N, s0) / L[0] ** 2), cross(lambda N: 4 * nst(k, rs, N, s0) / L[1] ** 2), cross(lambda N: pul(N, pi / 2)), cross(lambda N: pul(N, 2 * pi))))
# ---------- Lemmas 3.2 and 3.3 at configurations; r_s = 1, so rho = 3/(4 pi), R = N^(1/3), a = 2^(-1/3)
def prim(s, R): # antiderivative of s V(s)
    N = R ** 3; return np.where(s <= R, -(N / (2 * R ** 3)) * (1.5 * R * R * s * s - s ** 4 / 4), -(N / (2 * R ** 3)) * (1.5 * R ** 4 - R ** 4 / 4) - N * (s - R))
def energies(x):
    N = len(x); R = N ** (1 / 3); q = np.sqrt((x ** 2).sum(1)); V = np.where(q <= R, -(3 * R * R - q * q) / 2, -N / np.maximum(q, 1e-12)); u = max(q.min(), 1e-6); q1 = np.maximum(q, 1e-3)
    Va = (prim(q1 + A, R) - prim(np.abs(q1 - A), R)) / (2 * A * q1)      # mean of V over the sphere of radius a
    U = F = .6 * N * N / R; U += V.sum(); F += Va.sum() + N / (2 * A)
    for i in range(0, N, 100):
        d = np.sqrt(((x[i:i + 100, None] - x[None]) ** 2).sum(2)); j = np.arange(N)[None] > np.arange(i, min(i + 100, N))[:, None]; e = d[j]
        U += (1 / e).sum(); F += np.where(e < 2 * A, 1 / A - e / (4 * A * A), 1 / np.maximum(e, 1e-12)).sum()
    return U, F, int((q > R).sum()), R
def lattice(N):
    d = (4 * pi / 3) ** (1 / 3); m = int(N ** (1 / 3)) + 3; g = np.arange(-m, m + 1) * d; x = np.array(np.meshgrid(g, g, g)).reshape(3, -1).T + d * np.array([.21, .34, .42]); return x[np.argsort((x ** 2).sum(1))[:N]]
worst = 1e9; low = 0; ratio = 0
def look(x, tag):
    global worst, low, ratio
    U, F, Z, R = energies(x); N = len(x); s = (U - F) / N + KAP; worst = min(worst, s); low += (U - F) / N + .9 * KAP < 0
    l = np.exp(np.linspace(np.log(.25), np.log(4 * R), 3000)); b = (layer(l, max(F, 1e-12) / N, 1., N)).min(); ratio = max(ratio, Z / N / b); return F / N, Z, b * N
for N in (40, 200, 1000, 4000):
    x = lattice(N); R = N ** (1 / 3)
    for lam in (1, 1.02, 1.05, 1.1, 1.2, 1.4, 2, 4, .7): look(lam * x, 'scaled')
    for c in range(12 if N < 1000 else 2):
        y = x.copy(); k = rng.integers(1, N // 3 + 2); i = np.argsort(-(y ** 2).sum(1))[:k]; y[i] *= ((R + rng.uniform(0, 1.5) + rng.exponential(1, k)) / np.sqrt((y[i] ** 2).sum(1)))[:, None]; look(y, 'pushed')
        y = rng.normal(size=(N, 3)) * R * rng.uniform(.2, .8); look(y, 'cloud'); y = x.copy(); y[: k] *= .1; look(y, 'clump')
U, F, Z, R = energies(np.zeros((1, 3))); test('kappa is exact for one electron at the centre', abs(U - F + KAP) < 1e-5, 'U - F + kappa = %.1e' % (U - F + KAP))
test('Lemma 3.2, U >= F - kappa N', worst >= -1e-9, 'smallest (U-F)/N + kappa = %.5f' % worst); control('Lemma 3.2 with .9 kappa', low == 0, 'violated %d times' % low)
test('Lemma 3.3, electrons outside', ratio <= 1, 'largest (number outside)/(bound) = %.3f' % ratio); control('Lemma 3.3 with a quarter of the bound', ratio <= .25)
# ---------- Lemma 3.1, ellipsoids: M = diag(w_j^2) - Hess V outside, in units of w_p^2
lo, hi, tr = 1e9, -1e9, 0
for _ in range(60):
    b = np.exp(rng.normal(size=3) * .6); b /= b.prod() ** (1 / 3); t = (np.arange(4000) + .5) / 4000 * pi / 2; s = np.tan(t) ** 2; ds = 2 * np.tan(t) / np.cos(t) ** 2 * (pi / 2 / 4000)
    def LL(lam):
        sc = lam + b.min() ** 2; S = lam + sc * s; D = np.sqrt((S[:, None] + b ** 2).prod(1)); return np.array([.5 * (sc * ds / ((S + q * q) * D)).sum() for q in b])
    L0 = LL(0.)
    for _ in range(8):
        lam = rng.exponential(.5) * rng.integers(0, 2) + 1e-9; u = rng.normal(size=3); u /= sqrt((u ** 2).sum()); x = u * np.sqrt(b ** 2 + lam); q = x / (b ** 2 + lam); gl = 2 * q / (q ** 2).sum()
        H = np.diag(LL(lam)) - .5 / np.sqrt((b ** 2 + lam).prod()) * np.outer(q, gl); e = np.linalg.eigvalsh(np.diag(L0) - H); lo = min(lo, e[0]); hi = max(hi, e[-1]); tr = max(tr, abs(np.trace(H)))
test('Lemma 3.1 at 480 points outside ellipsoids', lo > -2e-5 and hi < 1 + 2e-5 and tr < 2e-5, 'eigenvalues in [%.6f, %.6f], largest |Laplace V| %.1e' % (lo, hi, tr)); control('Lemma 3.1 with .9 w_p^2', hi <= .9)
end()
