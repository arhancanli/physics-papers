"""Program B for e_2(b) (floating point), written independently of coefficient.py from the definition of the model: Gauss rule for the Poisson law, own smooth
form factor in log k. Order of the limits kappa -> 0, Lambda -> oo, b -> 0 after alpha -> 0.   usage: python -B coefficient2.py"""
import numpy as np
from math import lgamma
from common import Tests
pi = np.pi; T = Tests()
def fT(k, W): return 1/(W*((k+W)**2-1))
def step(t): t = np.clip(t, 1e-9, 1-1e-9); a = np.exp(-1/t); c = np.exp(-1/(1-t)); return a/(a+c)
def rho(k, kap, Lam):
    r = np.ones_like(k)
    if kap > 0: r = r*step(np.log(k/kap)/np.log(2))
    if np.isfinite(Lam): r = r*step(np.log(Lam/k)/np.log(2))
    return np.where((k <= kap) | (k >= Lam), 0, r)
rhoA = lambda k, kap, Lam: step((k-kap)/kap)*step((Lam-k)/(Lam/2))   # form factor of program A, for the comparison only
xc, wc = np.polynomial.legendre.leggauss(16); xc = (xc+1)/2; wc = wc/2; xg, wg = np.polynomial.legendre.leggauss(10)
def nodes(u, N):   # Gauss quadrature of the Poisson law with mean u (Charlier polynomials), centred
    n = np.arange(N); J = np.zeros(u.shape+(N, N)); J[..., n, n] = n; o = np.sqrt(n[1:]*u[..., None]); J[..., n[1:], n[:-1]] = o; J[..., n[:-1], n[1:]] = o
    y, V = np.linalg.eigh(J); return y, V[..., 0, :]**2
def diffF(k, b, N, shift=1):   # average over directions of F_b - F_0; shift = 1: the spin-down part sits one Landau level higher
    c = xc[None, :]; s2 = 1-c*c; kk = k[:, None]; y, w = nodes(kk**2*s2/(2*b), N); X = (1+kk**2)[..., None]
    Wm = np.sqrt(np.maximum(X+2*b*y, 1.)); Wd = np.sqrt(np.maximum(X+2*b*(y+shift), 1.)); W0 = np.sqrt(1+k*k); k3 = kk[..., None]
    t = (w*fT(k3, Wm)).sum(-1)*s2+(w*fT(k3, Wd)).sum(-1)*(1+c*c); return (2*pi*t+2*pi/kk**2*(w/Wm).sum(-1))@wc-2*pi*(2*fT(k, W0)+1/(k*k*W0))
def grid(lo, hi, h=.35):
    n = max(2, int(np.ceil(np.log(hi/lo)/h))); e = np.log(lo)+np.log(hi/lo)*np.arange(n+1)/n
    l = (e[:-1, None]+e[1:, None])/2+(e[1]-e[0])/2*xg[None, :]; k = np.exp(l).ravel(); return k, (np.repeat((e[1]-e[0])/2, n*10)*np.tile(wg, n))*k
def coef(kap, Lam, b, shift=1, form=rho, h=.35):   # -2 (e_2(b)-e_2(0))/b in units of 1/(2 pi)
    k, w = grid(kap if kap > 0 else 1e-9*min(1, b*1e3), Lam if np.isfinite(Lam) else 1e4, h); N = 40 if b > .02 else (24 if b > 1e-3 else 12); tot = 0
    for i in range(0, len(k), 40): q = k[i:i+40]; tot += (w[i:i+40]*form(q, kap, Lam)**2*q**2*diffF(q, b, N, shift)).sum()/(2*pi*pi)
    return -4*pi*tot/b
def sprime(k):
    W = np.sqrt(1+k*k); P = W*((k+W)**2-1); P1 = (k+W)**2-1+2*W*(k+W); P2 = 4*(k+W)+2*W
    fw = -P1/P**2; fww = -P2/P**2+2*P1**2/P**3; fx = fw/(2*W); fxx = (fww/(2*W)-fw/(2*W*W))/(2*W); return k*k/pi*((4/3)*k*k*fxx+(8/3)*fx+.5*W**-5)
closed = lambda k: (lambda W: (k*k/W**5-1/(2*W**3)+(k-W)/3+1/(6*W))/pi)(np.sqrt(1+k*k))
def slim(kap, Lam): k, w = grid(kap if kap > 0 else 1e-9, Lam if np.isfinite(Lam) else 1e5); return -4*pi*(w*rho(k, kap, Lam)**2*sprime(k)).sum()
if __name__ == '__main__':
    kt = np.array([.01, .3, 1, 3, 20.]); T.test('slope density against the closed form', np.abs(sprime(kt)/closed(kt)-1).max() < 1e-9)
    err = 0
    for k, b in ((.3, .1), (2., .25), (.02, .01)):
        c = xc; s2 = 1-c*c; m = np.arange(400)[:, None]; u = k*k*s2/(2*b); lg = np.array([lgamma(j+1) for j in range(400)])[:, None]; P = np.exp(-u+m*np.log(u)-lg)
        W = np.sqrt(1+k*k*c*c+2*b*m); Wd = np.sqrt(1+k*k*c*c+2*b*(m+1)); W0 = np.sqrt(1+k*k)
        d = ((2*pi*((P*fT(k, W)).sum(0)*s2+(P*fT(k, Wd)).sum(0)*(1+c*c))+2*pi/k/k*(P/W).sum(0))*wc).sum()-2*pi*(2*fT(k, W0)+1/(k*k*W0)); err = max(err, abs(d-diffF(np.array([k]), b, 40)[0]))
    T.test('Gauss rule against the direct Poisson sum', err < 1e-9)
    for kap, Lam, b in ((.5, 4., .2), (.5, 4., .05), (.2, 6., .1)): print(f'COMPARE {kap} {Lam} {b} {coef(kap, Lam, b, form=rhoA, h=.06):.6f}')
    print('no cut-off, shift of the lowest level/(alpha b) at b = .02, .1, .5:', [round(float(-coef(0, np.inf, b)/(4*pi)), 5) for b in (.02, .1, .5)])
    seq = [1e-1, 1e-2, 1e-3, 1e-4]; f = lambda v: ' '.join(f'{x:.4f}' for x in v)
    A = [slim(q, 8.) for q in seq], [slim(0, L) for L in (8., 32., 128., 1e3)]; print('order b, kappa, Lambda :', f(A[0]), '|', f(A[1]))
    B = [coef(0, 8., b) for b in seq], [slim(0, L) for L in (8., 32., 128., 1e3)]; print('order kappa, b, Lambda :', f(B[0]), '|', f(B[1]))
    C = [coef(q, np.inf, .1) for q in seq], [coef(0, np.inf, b) for b in seq]; print('order Lambda, kappa, b :', f(C[0]), '|', f(C[1]))
    D = [[coef(t, 1/t, t) for t in seq], [coef(t, 1/t, t**3) for t in seq[:3]], [coef(t**3, t**-.5, t) for t in seq], [coef(t, 1/t, t*t) for t in seq[:3]]]
    for n, v in zip(('kappa=b=1/Lambda', 'b=kappa^3=1/Lambda^3', 'kappa=b^3, Lambda=b^-1/2', 'b=kappa^2=1/Lambda^2'), D): print('path', n, ':', f(v))
    T.test('every order and every path tends to 1', all(abs(v[-1]-1) < .02 for v in (A[1], B[1], C[1], *D)))
    worst = max((abs(coef(kap, Lam, b)-1)/(kap+Lam**-2+b*np.log(1/b)), kap, Lam, b) for kap in (.5, .25, .1, .03, .01, 1e-3, 1e-4, 1e-6) for Lam in (1., 2., 4., 10., 30., 100., 1e3) if 4*kap <= Lam for b in (.25, .1, .03, .01, 1e-3, 1e-4, 1e-5, 1e-6))
    T.test('uniform bound |coefficient - 1| <= C (kappa + Lambda^-2 + b log 1/b) on a grid', worst[0] < 5, 'largest quotient %.3f at' % worst[0], worst[1:])
    bad = [coef(0, np.inf, b, shift=0) for b in seq]; T.control('spin-down part not shifted by one Landau level', abs(bad[-1]-1) > .5, f(bad)); T.end()
