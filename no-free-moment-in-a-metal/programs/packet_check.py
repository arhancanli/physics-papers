"""Tests of the reduction: metal = half chain with a smeared contact f + rest without states near E_F. Floating point.
A: f(j) falls fast; Green functions agree.  B: error of the lemma for slow fields.  C: free energy of the half chain against the local formula.  D: displaced charge x0."""
import numpy as np, sys
from scipy.linalg import solve_banded
from common import cubic, bump, memory
NK, NJ = 4096, 300
k = (np.arange(NK) + .5) * np.pi / NK
def contact(EF, unit):
    E = 2 * np.cos(k)                       # chain band, hopping 1, any sign convention
    inside = np.abs(E) < 1.5
    rho = np.zeros(NK); rho[inside] = np.interp(E[inside], *grid(EF, unit))
    fh = bump(E) * np.sqrt(2 * np.sin(k) * rho)
    j = np.arange(NJ)
    return np.sqrt(2 / np.pi) * (np.sin(np.outer(j + 1, k)) @ fh) * np.pi / NK
_g = {}
def grid(EF, unit):
    if (EF, unit) not in _g:
        x = np.linspace(-1.6, 1.6, 641); _g[EF, unit] = (x, unit * cubic(EF + unit * x))
    return _g[EF, unit]
def resolvent(z, f, u, y, s):
    """<f,(z + s u/2 - h^y)^{-1} f>, h = hopping +1 (same spectrum as -1 after the gauge (-1)^j)"""
    n = len(u); ab = np.zeros((3, n), complex)
    ab[1] = z + s * u / 2; ab[0, 1:] = -(1 + y[:-1]); ab[2, :-1] = -(1 + y[:-1])
    b = np.zeros(n, complex); b[:NJ] = f
    return f @ solve_banded((1, 1), ab, b)[:NJ]
eta = lambda s: np.where(s <= 0, 0., np.where(s >= 1, 1., 1 - bump(np.clip(s, 0, 1), 0., 1.)))
def profile(t, a, R, n):
    """u_t(j), y_t(j) for F = a L(r), r^2 = t^2 + j^2/4"""
    l = np.log(R); j = np.arange(n + 1)
    G = np.linspace(0, l, 20001); d = eta(G) * eta(l - G); c = np.concatenate([[0], np.cumsum(.5 * (d[1:] + d[:-1]) * np.diff(G))]); c = c[-1] - c
    r = np.sqrt(t * t + j * j / 4); F = a * np.interp(np.log(r), G, c, right=0.)
    u = a * t * eta(np.log(r)) * eta(l - np.log(r)) / r**2
    return u[:n], np.cosh(np.diff(F) / 2) - 1
ok = []
for EF, unit in ((1.3, .3), (0., .9), (3.1, .5), (-5., .45)):
    f = contact(EF, unit)
    j = np.arange(NJ)
    print("E_F=%.1f unit %.2f: |f|^2=%.4f; max |f_j|(1+j)^5 on 20-40, 40-80, 80-160: %s; sum |f|(1+j)^3 = %.1f" % (EF, unit, f @ f,
        " ".join("%.1e" % (np.abs(f) * (1 + j)**5)[a:2 * a].max() for a in (20, 40, 80)), (np.abs(f) * (1 + j)**3).sum()))
    x = np.linspace(-1.5, 1.5, 6001); rho = np.interp(x, *grid(EF, unit)); z = .2 + .1j
    print("  A: corner function of the chain part %s, from the density %s" % (np.round(resolvent(z, f, np.zeros(3000), np.zeros(3000), 1), 7), np.round(np.trapezoid(bump(x)**2 * rho / (z - x), x), 7)))
    row = []
    for t in (8, 16, 32, 64):
        T, n = 1. / t, 50 * t + NJ
        u, y = profile(t, 2., 40. * t, n); o = 0 * y; h = u[0]
        wn = (2 * np.arange(0, int(12 * t / (2 * np.pi)) + 1) + 1) * np.pi * T; e1 = e2 = 0.
        for w in wn:
            for s in (1, -1):
                g0 = resolvent(1j * w, f, 0 * u + h, o, s)
                e1 += 2 * T * abs(resolvent(1j * w, f, u, o, s) - g0); e2 += 2 * T * abs(resolvent(1j * w, f, u, y, s) - g0)
        # free energy of the half chain against the local formula (rho_F = 1/(2 pi), v = 2)
        W = (2 * np.arange(0, 60 * t) + 1) * np.pi * T; p0 = 0.
        for s in (1, -1):
            X = .5 * 1j * (W - np.sqrt(W * W + 4)); X0 = X.copy(); tot = 0 * W
            for i in range(n - 1, -1, -1):
                X = 1 / (1j * W + s * u[i] / 2 - (1 + y[i])**2 * X); tot += np.log(np.abs(X0 / X))
            p0 += 2 * T * tot.sum() + tot[-1] * W[-1]**2 / (np.pi * (W[-1] + np.pi * T))   # tail ~ 1/w^2
        loc = (u * u).sum() / (8 * np.pi) + 4 / np.pi * y.sum()
        row.append((e1 * t * t / h / (1 + np.log(t)), e2 * t * t / (1 + np.log(t)), (p0 - loc) * t * t / (1 + np.log(t))))
        memory()
    ok += [row[-1][i] < row[0][i] for i in range(3)]
    print("  B: E(u,0) t^2/(h(1+log t)) %s; E(u,y) t^2/(1+log t) %s\n  C: (p0 - local formula) t^2/(1+log t) %s" % tuple(" ".join("%.4f" % r[i] for r in row) for i in range(3)))
def x0(g, J): return (np.angle(1 - J / 4 * g) + np.angle(1 + J / 4 * np.conj(g))) / np.pi
e = np.concatenate([np.linspace(-6, 6, 4801)]); r = cubic(e + 1e-9)
print("norm of the cubic density %.5f" % np.trapezoid(r, e))
for EF in (0., 1.3, 3.1, 5.5, -5.):
    rr = np.interp(EF, e, r); pv = np.sum((r[:-1] + r[1:]) / 2 * np.log(np.abs((EF + 1e-7 - e[:-1]) / (EF + 1e-7 - e[1:]))))
    g = pv - 1j * np.pi * rr
    print("D: E_F=%.1f rho=%.4f g'=%.4f  x0(J=.1,1,4,20) = %s   J=-1: %.4f" % (EF, rr, pv, " ".join("%.4f" % x0(g, J) for J in (.1, 1., 4., 20.)), x0(g, -1.)))
# Gauss quadrature of the part above the gap: error of exp(-tau E)/(1+exp(-beta E)) uniform in beta
xg, wg = np.polynomial.legendre.leggauss(3000); top = (6 - 1.3) / .3; X = 1 + (top - 1) * (xg + 1) / 2
m = wg * (top - 1) / 2 * (1 - bump(X)**2) * .3 * cubic(1.3 + .3 * X); m0 = m.sum()
q = [np.sqrt(m / m0)]; al, be = [], []
for i in range(40):
    v = X * q[-1]; al.append(q[-1] @ v); v = v - al[-1] * q[-1] - (be[-1] * q[-2] if i else 0)
    for r_ in q: v = v - r_ * (r_ @ v)
    be.append(np.linalg.norm(v)); q.append(v / be[-1])
for N in (5, 10, 20, 40):
    if N == 40: ok.append(max(err) < 1e-9)
    th, U = np.linalg.eigh(np.diag(al[:N]) + np.diag(be[:N - 1], 1) + np.diag(be[:N - 1], -1)); err = []
    for b in (4., 16., 64., 256.):
        tau = np.linspace(0, b, 801); k1 = lambda E: np.exp(-np.outer(tau, E)) / (1 + np.exp(-b * E))
        err.append(np.abs(k1(X) @ m - m0 * (k1(th) @ U[0]**2)).max())
    print("Gauss, %2d nodes (lowest %.3f): largest error of the propagator for beta=4,16,64,256: %s" % (N, th[0], " ".join("%.1e" % v for v in err)))
print("controls: no density at E_F, g=.3: x0(J=1) = %.4f (no gain, as it must be); J<0 above is negative" % x0(.3 - 0j, 1.))
ok += [abs(x0(.3 - 0j, 1.)) < 1e-9, x0(.1335 - .45j, -1.) < 0, x0(.1335 - .45j, 1.) > 0]
print("ALL PASS" if all(ok) else "FAIL", "peak %d MB" % memory()); sys.exit(0 if all(ok) else 1)
