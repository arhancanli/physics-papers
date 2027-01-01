"""Numerical test of Lemma 2 and Theorem 3 (Ginzburg-Landau; length xi, field Hc2, energy density mu0 Hc^2/2).
Part 1: the two analytic upper bounds of Lemma 2 together lie below b(1 + ln 1/b).
Part 2: irregular superconductors S in a long cylinder, lattice Ginzburg-Landau with field energy, minimised from several starts."""
import numpy as np, resource, sys, time
from scipy.optimize import minimize
from scipy.ndimage import gaussian_filter
rng = np.random.default_rng(11); T0 = time.time()
q = np.exp(2j * np.pi * (.5 + .5j * np.sqrt(3))); eta = np.exp(1j * np.pi * (.5 + .5j * np.sqrt(3)) / 12) * np.prod([1 - q**k for k in range(1, 40)])
gam = -np.log(2 * np.pi * abs(eta)**2 * np.sqrt(np.sqrt(3) / 2)); delta = gam + .5 * np.log(np.pi) + .75
k = np.arange(-30, 31); K, L = np.meshgrid(k, k); beta = np.exp(-np.pi * (K**2 + K * L + L**2) * 2 / np.sqrt(3)).sum()
core = lambda b: b * (np.log(1 / b) + np.log(2) - np.log(6) + 1.5 + 2 * delta + 3 * b - 1.5 * b * b); lll = lambda b: 1 - (1 - b)**2 / beta
b = np.linspace(1e-6, 1, 200001); up = np.where(b <= .22, core(b), lll(b)); g = (up - b * (1 - np.log(b)))
print('part 1: delta %.5f, beta %.5f, max of (upper bound) - b(1+ln 1/b) over (0,1]: %.2e' % (delta, beta, g.max()))
for bb in (.001, .05, .2):   # round cell with |psi| = min(r/c, 1), c^2 = 6, integrated numerically against the closed form without 2 delta
    Rc = np.sqrt(2 / bb); r = (np.arange(400000) + .5) * Rc / 400000; f = np.minimum(r / 6**.5, 1); fp = (r < 6**.5) / 6**.5; qq = 1 / r - r / Rc**2
    num = ((1 - f * f)**2 + 2 * fp**2 + 2 * f * f * qq**2) @ r * 2 * Rc / 400000 / Rc**2
    print('   round cell b = %.3f: integral %.6f, closed form %.6f' % (bb, num, core(bb) - 2 * bb * delta))
n = 56; h = .5; c = (np.arange(n) - (n - 1) / 2) * h; X, Y = np.meshgrid(c, c, indexing='ij')
def energy(z, S, B, kap, grad=True):
    ps = (z[:n * n] + 1j * z[n * n:2 * n * n]).reshape(n, n) * S; m = 2 * n * n; ax = z[m:m + (n - 1) * n].reshape(n - 1, n); ay = z[m + (n - 1) * n:].reshape(n, n - 1)
    A0x = -B * h * Y[:-1]/2; A0y = B * h * X[:, :-1]/2; lx = S[:-1] * S[1:]; ly = S[:, :-1] * S[:, 1:]
    Ux = np.exp(1j * (A0x + ax)); Uy = np.exp(1j * (A0y + ay)); dx = (ps[1:] - Ux * ps[:-1]) * lx; dy = (ps[:, 1:] - Uy * ps[:, :-1]) * ly
    cu = ax[:, :-1] + ay[1:] - ax[:, 1:] - ay[:-1]; r = 1 - abs(ps)**2
    E = h * h * (S * r * r).sum() + 2 * (abs(dx)**2).sum() + 2 * (abs(dy)**2).sum() + 2 * kap**2 / h**2 * (cu**2).sum()
    gp = -4 * h * h * r * ps * S; gp[1:] += 4 * dx; gp[:-1] -= 4 * Ux.conj() * dx; gp[:, 1:] += 4 * dy; gp[:, :-1] -= 4 * Uy.conj() * dy
    gx = 4 * (dx.conj() * (-1j) * Ux * ps[:-1]).real; gy = 4 * (dy.conj() * (-1j) * Uy * ps[:, :-1]).real; mom = (-gx * h * Y[:-1] / 2).sum() + (gy * h * X[:, :-1] / 2).sum()   # dE/dB at fixed state, also at B = 0 (remanent moment)
    t = 4 * kap**2 / h**2 * cu; gx[:, :-1] += t; gx[:, 1:] -= t; gy[1:] += t; gy[:-1] -= t
    return (E, np.concatenate([(gp.real * S).ravel(), (gp.imag * S).ravel(), gx.ravel(), gy.ravel()])) if grad else (E, mom)
def relax(z, S, B, kap, it=1500):
    o = minimize(energy, z, (S, B, kap), jac=True, method='L-BFGS-B', options=dict(maxiter=it, maxcor=12, ftol=1e-11, gtol=1e-6)); return o.x
def start(S, B):
    z = np.zeros(2 * n * n + 2 * n * (n - 1)); N = max(1, int(round(B * (n * h)**2 / 2 / np.pi))); ph = np.ones((n, n), complex)
    for _ in range(N):
        a = rng.uniform(-n * h / 2, n * h / 2, 2); d = X - a[0] + 1j * (Y - a[1]); ph *= d / np.sqrt(abs(d)**2 + 2)
    z[:n * n] = (ph.real * S).ravel(); z[n * n:2 * n * n] = (ph.imag * S).ravel(); return z
def shape(t):
    if t == 0: return np.ones((n, n))
    if t == 1: return (np.hypot(X, Y) < 13.5) * 1.
    if t == 2: return ((np.hypot(X, Y) < 13.5) & (np.hypot(X, Y) > 10.5)) * 1.
    f = gaussian_filter(rng.normal(size=(n, n)), 3 + (t % 3) * 1.5, mode='wrap'); return (f > np.quantile(f, (.3, .5, .7)[t % 3])) * 1. if t % 2 else (abs(f) > np.quantile(abs(f), .4)) * 1.
bound = lambda b: b * (1 + np.log(1 / b)); viol = half = zf = cnt = 0; top = 0; dmax = 0
def lower(z, S, B, kap, k):
    Bs = np.linspace(B, 0, k); ms = [energy(z, S, B, kap, False)[1]]; E0 = energy(z, S, B, kap, False)[0]; zz = z
    for bb in Bs[1:]:
        zz = relax(zz + 1e-4 * rng.normal(size=len(zz)), S, bb, kap, 800); ms.append(energy(zz, S, bb, kap, False)[1])
    return -np.trapezoid(ms, Bs), E0 - energy(zz, S, 0., kap, False)[0]
coarse = []; fine = []
names = ('square', 'disc', 'ring'); print('part 2: shape, share of the cell, kappa, field: E/(bound) at equilibrium | 2<M>/(H1 L f) on lowering the field | on first raising it')
for t in range(9):
    S = shape(t); A = S.sum() * h * h
    for kap, B in ((3., .2), (10., .06), (10., .5)):
        zs = [relax(start(S, B), S, B, kap) for _ in range(3)]; Es = [energy(z, S, B, kap, False)[0] for z in zs]; z = zs[int(np.argmin(Es))]; E = min(Es); r1 = E / A / bound(B)
        if B == .5:
            cnt += 1; viol += r1 > 1; half += r1 > .5; top = max(top, r1); print('   %-7s %.2f %4.0f %.2f: %.3f' % (names[t] if t < 3 else 'random%d' % t, S.mean(), kap, B, r1), flush=True); continue
        W, dE = lower(z, S, B, kap, 13); Bs = np.linspace(B, 0, 13)
        if W > dE + .01 * E:                                     # the second law forbids this: integration error of 12 steps or a real failure?
            coarse.append((W - dE) / E); W, dE = lower(z, S, B, kap, 97); fine.append((W - dE) / E)
        zu = np.zeros_like(z); zu[:n * n] = S.ravel(); mu = [0.]
        for bb in Bs[::-1][1:]:
            zu = relax(zu + 1e-4 * rng.normal(size=len(zu)), S, bb, kap, 500); mu.append(energy(zu, S, bb, kap, False)[1])
        U = np.trapezoid(mu, Bs[::-1]); cnt += 1; viol += r1 > 1; half += r1 > .5; zf += U / A / bound(B) > 1; top = max(top, r1); dmax = max(dmax, W / A / bound(B))
        print('   %-7s %.2f %4.0f %.2f: %.3f | %.3f | %.3f' % (names[t] if t < 3 else 'random%d' % t, S.mean(), kap, B, r1, W / A / bound(B), U / A / bound(B)), flush=True)
print('%d cases: energy above the bound %d times (largest ratio %.3f); largest 2<M>/(H1 L f) on lowering the field %.3f' % (cnt, viol, top, dmax))
print('second law, work on lowering the field above the energy difference by more than .01 E: with 12 steps %d of 18 cases, excess/E %s; the same cases with 96 steps: %s' % (len(coarse), ' '.join('%.4f' % v for v in coarse), ' '.join('%.4f' % v for v in fine)))
print('controls: half the bound is exceeded %d times; the first rise of the field (not equilibrium) exceeds the bound %d times' % (half, zf))
pk = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1e6 if sys.platform == 'darwin' else 1e3); print('peak %.0f MB, %.0f s' % (pk, time.time() - T0))
