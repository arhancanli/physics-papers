"""Planar atom in a magnetic field, truncated Schroedinger equation against the finite-level atom of Theorem 1.   usage: a2_atom.py
Planar atom: s-levels g(0), s'(1, companion degenerate with the excited level), s''(1.9); p-levels e(1), p'(1.6), each M = +-1.
Photons: two circular channels, form factor h(w) ~ w^(3/2) exp(-w^2/2) (electric dipole, length gauge), at most two photons.
Zeeman term: +-b on p-levels and b*v between e and p' (quadratic Zeeman effect). Sector J_z = 1, start = e(M=+1) x vacuum.
Compared with the one-excitation (Friedrichs) atom of the theorem at time t with Gamma t = 4."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard()
import numpy as np
chk = lambda: check(150)
Es = np.array([0., 1., 1.9]); Ep = np.array([1., 1.6]); V = 0.5
d = np.array([[1., 0.6], [0.8, 0.5], [0.7, 0.9]])          # d[s,p]
def setup(g, dw, wmax=3.0):
    w = (np.arange(int(wmax/dw)) + 0.5)*dw
    h = g*0.35*w**1.5*np.exp(-w**2/2)*np.sqrt(dw)
    return w, h
def cheb(H, x, t, a, b):                                    # exp(-iHt)x, spectrum in [a,b]
    from scipy.special import jv
    c, r = (a+b)/2, (b-a)/2; z = r*t; n = int(z + 12*max(z,1)**(1/3) + 25)
    J = jv(np.arange(n), z)
    f = lambda y: (H(y) - c*y)/r
    T0, T1 = x.astype(complex), f(x.astype(complex)); y = J[0]*T0 + 2*(-1j)*J[1]*T1
    for k in range(2, n):
        T0, T1 = T1, 2*f(T1) - T0
        y += 2*(-1j)**k*J[k]*T1
        if k % 200 == 0: chk()
    return np.exp(-1j*c*t)*y
def run(g, b, dw):
    w, h = setup(g, dw); N = len(w); hv = np.array([[b, b*V], [b*V, b]])
    Wp, Wm = np.diag(Ep) + hv, np.diag(Ep) - hv
    sizes = [2, 3*N, 2*N*N, 2*N*N]; cut = np.cumsum(sizes)
    ww = w[:, None] + w[None, :]
    def H(x):
        a0 = x[:2]; a1 = x[2:cut[1]].reshape(3, N); pm = x[cut[1]:cut[2]].reshape(2, N, N); pp = x[cut[2]:].reshape(2, N, N)
        y = np.empty_like(x)
        y[:2] = Wp @ a0 + d.T @ (a1 @ h)
        r = a1*(Es[:, None] + w) + np.outer(d @ a0, h) + d @ (pm @ h) + np.sqrt(2)*(d @ (pp @ h))
        y[2:cut[1]] = r.ravel()
        q = d.T @ a1                                        # (2,N)
        y[cut[1]:cut[2]] = (np.tensordot(Wp, pm, 1) + pm*ww + q[:, :, None]*h).ravel()
        s = q[:, :, None]*h
        y[cut[2]:] = (np.tensordot(Wm, pp, 1) + pp*ww + (s + s.transpose(0, 2, 1))/np.sqrt(2)).ravel()
        return y
    G = 2*np.pi*(g*0.35*np.exp(-.5))**2*d[0, 0]**2          # golden rule at w = 1
    t = 4/G
    if t > 0.8*2*np.pi/dw: raise SystemExit('recurrence time too short')
    x = np.zeros(cut[-1]); x[0] = 1
    psi = cheb(H, x, t, -1.0, 9.0)
    # Friedrichs atom
    Le = -sum((h**2*d[s, 0]**2/(Es[s] + w - 1.0)).sum() for s in (1, 2))
    Lg = -2*sum((h**2*d[0, p]**2/(Ep[p] + w)).sum() for p in (0, 1))
    Me = 1.0 + b - (b*V)**2/(Ep[1] - Ep[0]) + Le
    HF = lambda y: np.concatenate(([Me*y[0] + d[0, 0]*(h @ y[1:])], (Lg + w)*y[1:] + d[0, 0]*h*y[0]))
    x = np.zeros(N+1); x[0] = 1
    phi = cheb(HF, x, t, -1.0, 6.0)
    psiK = np.concatenate((psi[:1], psi[2:2+N])); err = np.sqrt(max(0, np.linalg.norm(psiK-phi)**2 + np.linalg.norm(psi)**2 - np.linalg.norm(psiK)**2))
    Me, Lg = Me-Le, 0.0                                     # control: the level shifts of order g^2 are left out
    bad = cheb(HF, x, t, -1.0, 6.0); con = np.linalg.norm(psiK-bad)
    return con, t, err, np.linalg.norm(psi), abs(psi[0])**2, psi[2:2+N], phi[1:], w
print('start e(M=1) x vacuum, Gamma t = 4; survival probability of the formula e^-4 = %.4f' % np.exp(-4))
for g, dw in ((0.4, .055), (0.2828, .028), (0.2, .014)):
    G = 2*np.pi*(g*0.35*np.exp(-.5))**2
    for r in ((0, 1, -1, 5) if dw > .02 else (0, 1, -1)):
        con, t, err, nn, sv, fa, ff, w = run(g, r*G, dw)
        print('atom g=%.4f b/Gamma=%d error=%.4f ratio=%.4f control=%.3f survival=%.4f norm-1=%.0e' % (g, r, err, err/g, con, sv, nn-1), flush=True)
        if r == 1: fp, Fp = fa, ff
        if r == -1:
            c = np.vdot(fp, fa)/np.sqrt(np.vdot(fp, fp).real*np.vdot(fa, fa).real); cF = np.vdot(Fp, ff)
            print('overlap g=%.4f full=%.4f%+.4fi levels=%.4f%+.4fi' % (g, c.real, c.imag, cF.real, cF.imag), flush=True)
print('RESULT a2 done, MB', round(chk()))
