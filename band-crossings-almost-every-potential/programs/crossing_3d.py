#!/usr/bin/env python3
"""Three dimensions, floating point. At a fixed k a random potential is tuned until bands 2 and 3 touch there AND one
state of the touching pair has velocity zero (six equations). Checked at that point:
 1 the block E0 + c.q + sigma.(A q) has |A^(-T) c| = 1 (velocity zero and critical tilt are the same thing);
 2 the formulas for the change of phi = -R (b.grad_k H) psi_1 and of the velocity, against finite differences
   (control: without the R^2 term the formula is wrong);
 3 the six densities (three for the splitting, three for the velocity) are linearly independent.
Controls: with an inversion centre and even changes, and for product potentials, the splitting has rank 2 and 1, not 3.
 4 the two linear systems of the proof (orders 1/|z| and 1) by numerical differentiation, 40 digits;
 5 closed form of the density of states of a cone of tilt 2: each band has a jump in g'', the sum has none."""
import sys, numpy as np, resource, mpmath as mp
def peak():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1e6 if sys.platform == 'darwin' else 1e3)
    if m > 280: print('memory limit'); sys.exit(3)
    return m
SIG = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]], complex)
class Crystal:
    def __init__(s, B, k, harm, cut, kinds):
        r = range(-5, 6); A = np.array([(a, b, c) for a in r for b in r for c in r]); p = k + A @ B
        keep = (p**2).sum(1) <= cut if cut > 0 else np.abs(p).max(1) <= -cut;   # a product potential needs a product cut
        A = A[keep]; s.p = p[keep]; s.N = len(A); ix = {tuple(g): i for i, g in enumerate(A)}; s.Q = []
        for g in harm:
            M = np.zeros((s.N, s.N), complex)
            for i, a in enumerate(A):
                j = ix.get(tuple(a + g))
                if j is not None: M[j, i] = 1
            if 'c' in kinds: s.Q.append((M + M.T)/2)
            if 's' in kinds: s.Q.append((M - M.T)/2j)
        s.Q = np.array(s.Q); s.T = np.diag((s.p**2).sum(1)).astype(complex); s.D = 2*s.p
    def H(s, c): return s.T + np.tensordot(c, s.Q, 1)
    def level(s, H):
        w, U = np.linalg.eigh(H); F = U[:, 1:3]; z = (w[1] + w[2])/2; f = np.zeros(s.N); m = np.ones(s.N, bool); m[1:3] = 0; f[m] = 1/(w[m] - z)
        return w, F, z, (U*f) @ U.conj().T
    def block(s, F, b): return F.conj().T @ (s.D[:, b][:, None]*F)
    def cone(s, F):
        W = [s.block(F, b) for b in range(3)]; c = np.array([np.trace(x).real/2 for x in W])
        return c, np.array([[np.trace(SIG[i] @ W[b]).real/2 for b in range(3)] for i in range(3)])
def spin(n): w, U = np.linalg.eigh(np.tensordot(n, SIG, 1)); return U[:, 1]
def tune(X, c, velocity=True, steps=60):
    for it in range(steps):
        w, F, z, R = X.level(X.H(c)); h = np.array([0, 0, (w[1] - w[2])/2])
        Dh = np.array([[np.trace(SIG[i] @ (F.conj().T @ q @ F)).real/2 for q in X.Q] for i in range(3)])
        if not velocity:
            res = np.abs(h).max(); J = Dh; r = -h
        else:
            cc, A = X.cone(F); th = np.random.default_rng(0).normal(size=(400, 3)); th /= np.linalg.norm(th, axis=1)[:, None]
            n = th[np.argmin(np.linalg.norm(cc + th @ A, axis=1))]
            for _ in range(30):
                t = np.linalg.svd(n[None])[2][1:]; d = np.linalg.lstsq((t @ A).T, -(cc + n @ A), rcond=None)[0] @ t; d *= min(1, .3/np.linalg.norm(d)) if np.linalg.norm(d) > 0 else 1; n = n + d; n /= np.linalg.norm(n)
            psi = F @ spin(n); v = cc + n @ A; ph = -R @ (X.D*psi[:, None])
            Dv = np.array([[2*np.vdot(psi, q @ ph[:, b]).real for q in X.Q] for b in range(3)]); t = np.linalg.svd(n[None])[2][1:]
            J = np.block([[Dh, np.zeros((3, 2))], [Dv, (t @ A).T]]); r = -np.concatenate([h, v]); res = np.abs(r).max()
        if res < 1e-13: break
        d = np.linalg.lstsq(J, r, rcond=1e-9)[0][:len(c)]; c = c + d*min(1, .4/np.linalg.norm(d))
    return c, res, it, (n if velocity else None)
B = np.array([[1, 0, 0], [.2, .95, 0], [.1, .25, 1.05]]); k = np.array([.31, .17, -.23]) @ B; r3 = range(-2, 3); bad = 0
hs = sorted([g for g in [(a, b, c) for a in r3 for b in r3 for c in r3] if g > (0, 0, 0)], key=lambda g: np.linalg.norm(np.array(g) @ B))
for seed in (1, 2, 3, 4):
    g = np.random.default_rng(seed); X = Crystal(B, k, hs[:16], 9.0, 'cs'); c, res, it, n = tune(X, .25*g.normal(size=32)); H = X.H(c); w, F, z, R = X.level(H); cc, A = X.cone(F)
    tilt = np.linalg.norm(np.linalg.solve(A.T, cc)); psi = np.stack([F @ spin(n), F @ spin(-n)], 1)
    if res > 1e-11: print(f'crystal {seed}: no solution found'); continue
    q = np.tensordot(g.normal(size=32), X.Q, 1); b = g.normal(size=3); Hb = X.D @ b
    def fam(t):
        _, Ft, _, Rt = X.level(H + t*q); P = Ft @ Ft.conj().T; Y = P @ psi; s, V = np.linalg.eigh(Y.conj().T @ Y); Y = Y @ (V/np.sqrt(s)) @ V.conj().T
        return Y, -Rt @ (Hb*Y[:, 0]), np.vdot(Y[:, 0], Hb*Y[:, 0]).real
    t = 1e-4; a1, a2 = fam(t), fam(-t); dphi = (a1[1] - a2[1])/2/t; dv = (a1[2] - a2[2])/2/t; P = psi @ psi.conj().T; u = Hb*psi[:, 0]; phi = -R @ u; dz = np.trace(psi.conj().T @ q @ psi).real/2
    base = R @ (q @ (R @ u)) - dz*(R @ (R @ u)) - P @ (q @ (R @ (R @ u))) + R @ (Hb*(R @ (q @ psi[:, 0]))); r2 = -R @ (R @ (q @ (P @ u))); nr = np.linalg.norm(dphi)
    e1, e0, e2 = np.linalg.norm(base + r2 - dphi)/nr, np.linalg.norm(base - dphi)/nr, abs(2*np.vdot(psi[:, 0], q @ phi).real - dv)
    PH = -R @ (X.D*psi[:, :1]); rows = [[np.trace(SIG[i] @ (psi.conj().T @ Q @ psi)).real for Q in X.Q] for i in range(3)] + [[2*np.vdot(psi[:, 0], Q @ PH[:, j]).real for Q in X.Q] for j in range(3)]
    sv = np.linalg.svd(np.array(rows), compute_uv=False)
    print(f'crystal {seed}: {X.N} waves, {it} steps, residual {res:.0e}, det A {np.linalg.det(A):+.4f}, tilt-1 {tilt-1:+.1e}; d phi error {e1:.1e} (without R^2 term {e0:.1e}), d velocity error {e2:.1e}; singular values of the six densities {sv[0]:.2f} .. {sv[-1]:.4f}')
    bad += abs(tilt-1) > 1e-8 or e1 > 1e-5 or e0 < 1e-3 or e2 > 1e-5 or sv[-1] < 1e-4
E3 = np.eye(3)
for name, BB, hh, kinds in (('inversion centre, even changes', B, hs[:16], 'c'), ('product potential, product changes', E3, [(1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 0, 0), (0, 2, 0), (0, 0, 2)], 'cs')):
    X = Crystal(BB, np.array([.31, .17, -.23]) @ BB, hh, 9.0 if kinds == 'c' else -2.5, kinds); c, res, it, _ = tune(X, .25*np.random.default_rng(5).normal(size=len(X.Q)), False); w, F, z, R = X.level(X.H(c)); cc, A = X.cone(F)
    sv = np.linalg.svd(np.array([[np.trace(SIG[i] @ (F.conj().T @ Q @ F)).real/2 for Q in X.Q] for i in range(3)]), compute_uv=False); sa = np.linalg.svd(A, compute_uv=False)
    rk = int((sv > 1e-9).sum()); print(f'CONTROL {name}: bands touch (residual {res:.0e}), rank of the splitting {rk}, singular values of A ' + ' '.join(f'{x:.1e}' for x in sa)); bad += res > 1e-10 or rk != (2 if kinds == 'c' else 1) or sa[-1] > 1e-9
mp.mp.dps = 40; e = [mp.mpf(3)/13, mp.mpf(4)/13, mp.mpf(12)/13]; m0 = mp.mpf('.7'); m1 = lambda x: 2*x[0] - x[1] + x[2]/3
def L(f, x):
    h = mp.mpf(10)**-9; return -sum(f([x[j] + (h if j == i else 0) for j in range(3)]) + f([x[j] - (h if j == i else 0) for j in range(3)]) - 2*f(x) for i in range(3))/h**2 - f(x)
rr = lambda x: mp.sqrt(sum(a*a for a in x)); G = lambda x: mp.cos(rr(x))/(4*mp.pi*rr(x)); G2 = lambda x: -mp.sin(rr(x))/(8*mp.pi)
h2 = lambda x: x[0]*x[1] - 2*x[1]*x[2] + x[0]**2 - x[2]**2; H3 = lambda x: x[0]*x[1]*x[2] + x[0]**3 - 3*x[0]*x[1]**2
d = mp.mpf(10)**-4; x = [d*a for a in e]; F1 = lambda x: h2(x) - m0*rr(x)**2/6; F2 = lambda x: rr(x)**2*m1(x)/10 + H3(x)
t0 = L(G2, x) - G(x); t1 = L(lambda y: G(y)*F1(y) + G2(y)*m0, x)*mp.pi*d - (F1(e) + m0/2); t2 = L(lambda y: G(y)*F2(y) + G2(y)*m1(y), x) - (3*F2(e)/(2*mp.pi) + m1(e)/(4*mp.pi))
t3 = L(lambda y: G(y)*F1(y), x)*mp.pi*d - (F1(e) + m0/2)
print('linear systems: L G2 - G', mp.nstr(t0, 2), ', order 1/|z|', mp.nstr(t1, 2), ', order 1', mp.nstr(t2, 2), '; CONTROL without G2', mp.nstr(t3, 2)); bad += abs(t0) > 1e-3 or abs(t1) > 1e-3 or abs(t2) > 1e-3 or abs(t3) < 1e-2
from scipy.integrate import quad
def one(E, s):   # density of the band 2 y3 + s|y|, weight exp(-4|y|^2)
    f = lambda u: (lambda r: 2*np.pi*r*r*np.exp(-4*r*r)/abs(s + 2*u) if r > 0 else 0.)(E/(s + 2*u)); return quad(f, -1, -s/2, limit=400)[0] + quad(f, -s/2, 1, limit=400)[0]
er = max(abs(one(E, 1) - np.pi/8*np.exp(-4*E*E/(9 if E > 0 else 1))) + abs(one(E, 1) + one(E, -1) - np.pi/8*(np.exp(-4*E*E/9) + np.exp(-4*E*E))) for E in (-.5, -.2, -.05, .05, .2, .5))
print(f'cone of tilt 2: largest difference to the closed form {er:.1e}; jump of g\'\' of one band 8 pi/9 = {8*np.pi/9:.4f}, of the sum 0'); bad += er > 1e-6
print(f'peak memory {peak():.0f} MB'); print('PASSED' if not bad else 'FAILED'); sys.exit(bool(bad))
