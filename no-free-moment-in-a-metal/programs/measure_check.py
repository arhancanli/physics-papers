"""Exact small systems (bit strings for the fermions) and formulas of the paper. Floating point.
S1 Lemma 1: one measure, one number.  S2 inequality (8.1) for star hosts.  S3 Lemma 10 for the Anderson impurity, control U<0.  S4 Lemma 2.
S5 insulator: T chi_loc tends to a constant.  S6 Lemma 5(a) for the square lattice, control: packet with a cusp.  S7 kernel k(tau), control: density not stationary."""
import numpy as np, resource, sys
from scipy.special import ellipk
rng = np.random.default_rng(77)
def guard():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20
    if m > 280: sys.exit("STOP %d MB" % m)
    return m
def ops(n):                                      # n fermion modes, bit strings
    D = 1 << n; out = []
    for i in range(n):
        a = np.zeros((D, D))
        for x in range(D):
            if x >> i & 1: a[x ^ (1 << i), x] = (-1)**bin(x >> (i + 1)).count("1")
        out.append(a)
    return out
def kondo(h, v, J, ising=False):
    M = len(v); a = ops(2 * M); up, dn = a[:M], a[M:]; I = np.eye(4**M)
    H0 = sum(h[i, j] * (o[i].T @ o[j]) for o in (up, dn) for i in range(M) for j in range(M) if h[i, j] != 0)
    U, D = sum(v[i] * up[i] for i in range(M)), sum(v[i] * dn[i] for i in range(M))
    sz, sp = np.diag([.5, -.5]), np.array([[0, 1.], [0, 0]])
    H = np.kron(H0, np.eye(2)) + .5 * J * np.kron(U.T @ U - D.T @ D, sz)
    X = .5 * J * np.kron(D.T @ U, sp); H += X + X.T
    el = .5 * sum(u.T @ u - d.T @ d for u, d in zip(up, dn))
    return H, np.kron(I, sz), np.kron(el, np.eye(2)) + np.kron(I, sz)
def corr(H, S, b, taus):
    e, V = np.linalg.eigh(H); e -= e[0]; s = (V.T @ S @ V)**2; Z = np.exp(-b * e).sum()
    return np.array([np.exp(-(b - t) * e) @ s @ np.exp(-t * e) / Z for t in taus]), (e, V)
def lt(H, b): e = np.linalg.eigvalsh(H); return -b * e[0] + np.log(np.exp(-b * (e - e[0])).sum())
def fr(h, b): return np.logaddexp(0, -b * np.linalg.eigvalsh(h)).sum()
def jacobi(E, v):
    M = len(E); q = [v.copy()]; a, t = [], []
    for i in range(M):
        x = E * q[-1]; a.append(q[-1] @ x)
        for _ in range(2):
            for p in q: x = x - p * (p @ x)
        if i < M - 1: t.append(np.linalg.norm(x)); q.append(x / t[-1])
    return np.diag(a) - np.diag(t, 1) - np.diag(t, -1)
bad1, slack, e0 = 0., 9., np.array([1., 0, 0])
for it in range(25):
    E = np.sort(rng.uniform(-2, 2, 3)); v = rng.uniform(.3, 1, 3); v /= np.linalg.norm(v); J, b, h = rng.uniform(-4, 6), rng.uniform(1, 9), rng.uniform(0, 1.5)
    A, B = kondo(np.diag(E), v, J), kondo(jacobi(E, v), e0, J); t = np.linspace(0, b / 2, 5)
    zA = [lt(X[0] - h * X[2], b) - lt(X[0], b) for X in (A, B)]
    bad1 = max(bad1, np.abs(corr(A[0], A[1], b, t)[0] - corr(B[0], B[1], b, t)[0]).max(), abs(zA[0] - zA[1]))
    P = np.outer(v, v); free = lambda w: sum(fr(np.diag(E - s * w / 2), b) for s in (1, -1)); fz = lambda w: sum(fr(np.diag(E - s * w / 2) + s * J / 4 * P, b) for s in (1, -1))
    slack = min(slack, h / 2 + (fz(h) - fz(0) - free(h) + free(0)) / b - (zA[0] - free(h) + free(0)) / b)
print("S1: star against its Jacobi chain, 25 cases: largest difference of C_beta and log Zq %.1e\nS2: smallest slack of (8.1) for stars %.1e (must be >= 0)" % (bad1, slack))
w_, c_ = 9., 9.
for it in range(60):
    a = ops(6); E, t0, V, ed, b, h = rng.uniform(-1, 1, 2), rng.uniform(.3, 1.5), rng.uniform(.2, 1.5), rng.uniform(-4, 1), rng.uniform(1, 9), rng.uniform(0, 1.5)
    U = rng.uniform(0, 7) if it % 2 else -rng.uniform(1, 5)
    m = np.array([[ed, -V, 0], [-V, E[0], -t0], [0, -t0, E[1]]]); up, dn = a[:3], a[3:]
    H = sum(m[i, j] * (o[i].T @ o[j]) for o in (up, dn) for i in range(3) for j in range(3)); S = .5 * sum(u.T @ u - d.T @ d for u, d in zip(up, dn))
    H = H + U * (up[0].T @ up[0]) @ (dn[0].T @ dn[0]); ms = lambda s, w: m + np.diag([U if s < 0 else 0, 0, 0]) - s * w / 2 * np.eye(3)
    d = sum(fr(ms(s, h), b) - fr(ms(s, 0), b) for s in (1, -1)) / b - (lt(H - h * S, b) - lt(H, b)) / b
    if U > 0: w_ = min(w_, d)
    else: c_ = min(c_, d)
print("S3: smallest slack of Lemma 10 for U>0 %.1e (must be >= 0); control U<0: %.3f (must be < 0)" % (w_, c_))
# S4: one level at 0, three above the gap, against Gauss with 1 and 2 nodes
E, v = np.array([0., 1.05, 1.6, 2.4]), np.array([.6, .5, .45, 0]); v[3] = np.sqrt(1 - v @ v); b = 6.; t = np.linspace(0, b / 2, 7); J = 2.
ref = corr(*kondo(np.diag(E), v, J)[:2], b, t)[0]; out = []
m = np.linalg.norm(v[1:]); Q = jacobi(E[1:], v[1:] / m)
for N in (1, 2, 3):
    th, U = np.linalg.eigh(Q[:N, :N]); EE, vv = np.append(0., th), np.append(v[0], m * np.abs(U[0]))
    s = np.linspace(0, b, 400); S = lambda X, y: (np.exp(-np.outer(s, X)) / (1 + np.exp(-b * X))) @ y**2
    out.append("N=%d eta %.1e change %.1e" % (N, np.abs(S(E, v) - S(EE, vv)).max(), np.abs(ref - corr(*kondo(np.diag(EE), vv, J)[:2], b, t)[0]).max()))
print("S4: " + "; ".join(out))
for J in (.3, -.3, 0.):
    H, S, _ = kondo(np.diag([1.1, -1.3, 2.]), np.array([.6, .64, .48]) / np.linalg.norm([.6, .64, .48]), J); r = []
    for b in (4., 16., 64.): t = np.linspace(0, b, 801); r.append(np.trapezoid(corr(H, S, b, t)[0], t) / b)
    print("S5: insulator J=%4.1f: T chi_loc at beta=4,16,64: %s (free spin .25)" % (J, " ".join("%.4f" % x for x in r)))
# S6
def sq(E): return ellipk(np.clip(1 - (E / 4)**2, 0, 1 - 1e-15)) / (2 * np.pi**2) * (np.abs(E) < 4)
K = (np.arange(3000) + .5) * np.pi / 3000; EE = 2 * np.cos(K)
cut = np.where(np.abs(EE) < 1, 1., np.where(np.abs(EE) < 1.5, (1 - ((np.abs(EE) - 1) / .5)**6)**6, 0.))
def pack(rho): return np.sqrt(2 / np.pi) * (np.sin(np.outer(np.arange(160) + 1, K)) @ (cut * np.sqrt(2 * np.sin(K) * rho))) * np.pi / 3000
def test(f, t, n=640):
    j = np.arange(n); l = 9.; r = np.sqrt(t * t + j * j / 4.); u = 2 * t / r**2 * (r < np.exp(l)); F = -2 * np.log(np.sqrt(t * t + np.arange(n + 1)**2 / 4.)); y = np.cosh(np.diff(F) / 2) - 1; h = u[0]
    f = np.append(f, np.zeros(n - len(f))); o = np.ones(n - 1); m0 = np.diag(o, 1) + np.diag(o, -1); m1 = np.diag(1 + y[:-1], 1) + np.diag(1 + y[:-1], -1); best = [0., 0.]
    for s in (1, -1):
        e0_, V0 = np.linalg.eigh(m0 - s * np.diag(0 * u + h) / 2); g0 = (V0.T @ f)**2
        for k, mm in enumerate((m0, m1)):
            e1, V1 = np.linalg.eigh(mm - s * np.diag(u) / 2); g1 = (V1.T @ f)**2
            for w in np.geomspace(6. / 300, 1, 9):
                eps = h / t**2 * (1 + min(t, 1 / w)) + k / t**2
                best[k] = max(best[k], abs((g1 / (1j * w - e1)).sum() - (g0 / (1j * w - e0_)).sum()) / eps)
    guard(); return best
good, cusp = pack(.45 * sq(1 + .45 * EE)), pack(.1 * np.sqrt(np.abs(EE - .05)) + .02)
BEST, KK = [], []
for name, f in (("square lattice E_F=1", good), ("control: cusp of the density at .05", cusp)):
    BEST.append(max(test(f, 24.)));     print("S6: %-36s sum |f|(1+j)^3 = %8.0f; max |D|/eps_w for y=0 | y>0 at t=6,12,24: %s" % (name, (np.abs(f) * (1 + np.arange(160))**3).sum(), "  ".join("%.3f|%.3f" % tuple(test(f, t)) for t in (6., 12., 24.))))
    e_t = [np.sqrt(((((1 + np.arange(160)**2 / (4. * t * t))**.5 - 1) * f)**2).sum()) for t in (2., 4., 8., 16., 32.)]
    print("    |e^+ - e| t^2 at t=2..32: %s" % " ".join("%.3f" % (x * t * t) for x, t in zip(e_t, (2., 4., 8., 16., 32.))))
# S7 (zero temperature): k(tau) = tau int_0^inf rho(E_F+E) exp(-E tau) dE - rho(E_F) for tau > 0, the Fourier transform of w -> g'(iw)
from common import cubic
x, wx = np.polynomial.laguerre.laggauss(24)
for EF in (0., 3.1):
    r0 = cubic(EF)[0]; k = [(wx @ cubic(EF + x / y) - r0) * y * y for y in (10., 20., 40., 80.)]
    KK.append(abs(k[3] / k[0])); print("S7: E_F=%.1f: tau^2 k(tau) at 10,20,40,80: %s%s" % (EF, " ".join("%.4f" % v for v in k), "" if EF == 0 else "   (control, rho' != 0: grows like tau)"))
ok = [bad1 < 1e-10, slack > -1e-10, w_ > -1e-10, c_ < -.01, r[-1] > .2, BEST[1] > 5 * BEST[0], KK[0] < 1.5, KK[1] > 4]
print("ALL PASS" if all(ok) else "FAIL", [bool(x) for x in ok], "peak %d MB" % guard()); sys.exit(0 if all(ok) else 1)
