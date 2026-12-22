"""Comparison of eigenvalues (floating point; not part of the proof, but it would show a wrong equation, sign or axis condition).
1. pencil: eigenvalues of the matrices of program 1;  2. direct: a separate spectral code in primitive variables with the pressure constraint;
3. series: power series at r = 0 of the primitive equations and a 3x3 wall determinant, 60 digits.   Published: Meseguer and Trefethen 2003, Table 1."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, scipy.linalg as sl, mpmath as mp
from scipy.special import eval_jacobi, jn_zeros
import program1, program2, generate as G
def pencil(kind, n, a, R, q):
    P = G.fast(kind, n, q); M, K = G.ev(P, np.arange(P[3]*q), a, R); e = -sl.eigvals(K, M)/R; return e[np.argmax(e.real)]
def basis(m, J, x, wall=True):      # values and d/dr of r^m (1-t) P_j^(1,m) (wall) or r^m P_j^(0,m), t = r^2 = (1+x)/2
    t = (1+x)/2; r = np.sqrt(t); V = []; D = []; a = 1 if wall else 0
    for j in range(J):
        P = eval_jacobi(j, a, m, x); dP = 0*x if j == 0 else (j+a+m+1)*eval_jacobi(j-1, a+1, m+1, x)
        g, dg = ((1-t)*P, (1-t)*dP-P) if wall else (P, dP); s = np.sqrt(np.sum((r**m*g)**2)) or 1
        V.append(r**m*g/s); D.append((2*r**(m+1)*dg+(m*r**(m-1) if m else 0)*g)/s)
    return np.array(V).T, np.array(D).T
def direct(n, al, Re, J=50):
    x, wt = np.polynomial.legendre.leggauss(2*J+2*n+12); wt = wt/4; r = np.sqrt((1+x)/2); O = np.zeros((len(x), J)); S = wt[:, None]
    Vp, Gp = basis(abs(n+1), J, x); Vm, Gm = basis(abs(n-1), J, x); Vw, Gw = basis(abs(n), J, x); Pq, _ = basis(abs(n), J+2, x, False)
    up, um, w = np.hstack((Vp, O, O)), np.hstack((O, Vm, O)), np.hstack((O, O, Vw)); dp, dm, dw = np.hstack((Gp, O, O)), np.hstack((O, Gm, O)), np.hstack((O, O, Gw))
    def ip(a, b, f=1.): return a.conj().T@(S*(f if np.isscalar(f) else f[:, None])*b)
    M = (ip(up, up)+ip(um, um))/2+ip(w, w); W = 1-r*r
    L = (ip(dp, dp)+ip(up, up, (n+1)**2/r**2)+ip(dm, dm)+ip(um, um, (n-1)**2/r**2))/2+ip(dw, dw)+ip(w, w, n*n/r**2)+al**2*M
    X = 1j*al*((ip(up, up, W)+ip(um, um, W))/2+ip(w, w, W))+ip(w, (up+um)/2, -2*r); div = (dp+(n+1)*up/r[:, None]+dm-(n-1)*um/r[:, None])/2+1j*al*w
    U, s, Vh = np.linalg.svd(ip(Pq, div)); Z = Vh[(s > 1e-11*s[0]).sum():].conj().T; e = sl.eigvals(-Z.conj().T@(L/Re+X)@Z, Z.conj().T@M@Z)
    e = e[np.isfinite(e)]; return e[np.argsort(-e.real)]
def series(n, al, R, start):
    mp.mp.dps = 60; I = mp.mpc(0, 1); al, R = mp.mpf(al), mp.mpf(R)
    def wall(sig):
        s = sig*R; ik = I*al*R; a2 = al*al; N = int(60+6*float(al*R)**0.5); cols = []; g = a2+s+ik
        for ini in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
            a, b, c = [[mp.mpc(v)] for v in ini]
            for j in range(1, N):
                am = a[j-2] if j > 1 else 0; bm = b[j-2] if j > 1 else 0; cj = (a2*c[j-1]+2*ik*(am+b[j-1]))/(4*j*(j+n)); c.append(cj)
                a.append((g*a[j-1]-ik*am+2*j*cj)/(4*j*(j+n+1))); b.append((g*b[j-1]-ik*bm+(2*n+2*j-2)*c[j-1])/(4*j*(j+n-1)) if j+n-1 > 0 else mp.mpc(0))
            cols.append([sum(a), sum(b), sum((n+1+2*j)*a[j]+(n-1+2*j)*b[j] for j in range(N))])
        return mp.det(mp.matrix(cols))
    return mp.findroot(wall, (mp.mpc(start), mp.mpc(start)*(1+mp.mpf(10)**-6)), solver='secant', tol=1e-40, verify=False)
print('largest difference of the forms of the two programs:', max(np.abs(G.fl(x)-y.m).max() for kind, n in (('axi', 0), ('pipe', 1), ('pipe', 2), ('pipe', 5), ('pipe', 20))
      for X, Y in zip(program1.pieces(kind, n, 14)[:3], program2.getforms(kind, n, 14)[:3]) for x, y in zip(X, Y)))
pub = {(1, 1., 1000.): '-0.0708640053 -0.8467498288i', (1, 1., 10000.): '-0.0227049146 -0.9514811947i', (1, 0., 1000.): '-0.0146819706'}
for n, a, R, q in ((1, 1., 1000., 40), (1, 1., 3000., 50), (1, 1., 10000., 70), (1, .5, 1000., 40), (2, 1., 3000., 50), (0, 1., 3000., 50), (1, 0., 1000., 30)):
    z = pencil('pipe' if n else 'axi', n, a, R, q); D = direct(n, a, R, q+5); d = D[0]; s = mp.nstr(series(n, a, R, z), 18) if n and a else '-'
    print(f"n {n} alpha {a} Re {R:.0f}: pencil {z.real:.11f} {z.imag:+.11f}i | direct (all modes) {d.real:.11f} {d.imag:+.11f}i | series {s} | published {pub.get((n, a, R), '-')}"+(f" | direct, second mode (n = 0: one of the two is swirl) {D[1].real:.11f} {D[1].imag:+.11f}i" if n == 0 else ''), flush=True)
print('alpha = 0, n = 1, Re = 1000, exact: %.12f; energy bound for the swirl, n = 0, alpha = 1, Re = 3000: real part at most %.9f' % (-jn_zeros(1, 1)[0]**2/1000, -(jn_zeros(1, 1)[0]**2+1)/3000))
c = 1j*pencil('channel', 0, 1., 10000., 90); print('plane Poiseuille, alpha 1, Re 10000: c = %.8f %+.8fi   (Orszag 1971: 0.23752649 +0.00373967i)' % (c.real, c.imag)); print('RESULT eigenvalue comparison done')
