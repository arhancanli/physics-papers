# Direct solution of the M equations (2.9) of the paper. s-polarisation, a = c = 1, Gaussian units, k = omega.
# K0 = static part (sum over the other atoms in space, no cut-off) + dynamic difference (sum over G up to |G| r0 = 60; it converges fast).
import math, os, sys
import numpy as np
from scipy.special import jv, zeta
from scipy.optimize import brentq
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, mem
guard()
PI = np.pi
VS, VSS, VDD = 0.1661, 0.4143, 0.1664            # Lemma 4.1: V*, V**, sum d^2 V_d
C1, C2, C3, W = 3.43, 1.76, 3.91, 0.046          # Lemma 4.3
def gh(Q, r0):                                   # form factor 48 J_3(x)/x^3, x = Q r0
    x = np.maximum(np.asarray(Q, float)*r0, 1e-4); return 48*jv(3, x)/x**3
def K0static(r0):
    """(1/2) sum_n ((3/2)_n/n!)^2 <w^(2n)> sum' R^-(3+2n): static field of the other atoms of the layer"""
    a = [6.0/(math.factorial(j)*math.factorial(j+3)) for j in range(14)]; out = 0.
    for n in range(14):
        w = math.factorial(n)**2*r0**(2*n)*sum(a[i]*a[n-i] for i in range(n+1)); c = math.gamma(1.5+n)/math.gamma(1.5)/math.factorial(n); s = 1.5+n
        out += 0.5*c*c*w*4*zeta(s, 1)*(zeta(s, 0.25)-zeta(s, 0.75))/4**s
    return out
class Lat:                                       # lattice sums; G_y >= 0 only, weight 2 for G_y > 0
    def __init__(s, r0, cut=60.):
        s.r0 = r0; m = int(np.ceil(cut/r0/(2*PI))); X, Y = np.meshgrid(np.arange(-m, m+1), np.arange(0, m+1)); o = (X != 0) | (Y != 0)
        s.gx, s.gy, s.wt = 2*PI*X[o], 2*PI*Y[o], np.where(Y[o] > 0, 2., 1.); s.st = K0static(r0)
        G = np.hypot(s.gx, s.gy); s.S0 = 2*PI*gh(G, r0)**2*s.gy**2/G
        n = (np.abs(s.gx) < 40) & (s.gy < 40); s.nx, s.ny, s.nw = s.gx[n], s.gy[n], s.wt[n]
    def K0(s, k, q):
        P = np.hypot(s.gx+q, s.gy); return s.st+np.sum(s.wt*(2*PI*gh(P, s.r0)**2*(k*k-s.gy**2)/np.sqrt(P*P-k*k)+s.S0))
    def v(s, k, q, d):
        P = np.hypot(s.nx+q, s.ny); S = np.sqrt(P*P-k*k); return 2*PI*np.sum(s.nw*gh(P, s.r0)**2*(k*k-s.ny**2)/S*np.exp(-S*d))
    def J(s, k, q, Q): return s.K0(k, q)+2*sum(s.v(k, q, d)*np.cos(Q*d) for d in range(1, 7))
def solve(L, ainv, k, q, M):
    """ainv = 1/alpha. Returns T, R, p and the coefficients."""
    mem(); kap = np.sqrt(k*k-q*q); K0 = L.K0(k, q); vs = [L.v(k, q, d) for d in range(1, 7)]; g = float(gh(q, L.r0)); c0 = 2j*PI*k*k/kap*g*g
    z = np.arange(M)+0.5; A = -c0*np.exp(1j*kap*np.abs(z[:, None]-z[None, :])); i = np.arange(M); A[i, i] += ainv-K0
    for d in range(1, min(6, M-1)+1): i = np.arange(M-d); A[i, i+d] -= vs[d-1]; A[i+d, i] -= vs[d-1]
    p = np.linalg.solve(A, g*np.exp(1j*kap*z))
    return 1+c0/g*np.sum(p*np.exp(-1j*kap*z)), c0/g*np.sum(p*np.exp(1j*kap*z)), p, dict(kap=kap, K0=K0, vs=vs, g=g, c0=c0)
def bloch(ainv, k, q, I):                        # the root of (3.2)
    kap = I['kap']; b = lambda Q: ainv-I['K0']-2*sum(v*np.cos(Q*(d+1)) for d, v in enumerate(I['vs']))
    f = lambda Q: b(Q)*2*np.sin((Q-kap)/2)*np.sin((Q+kap)/2)-2*PI*k*k/kap*I['g']**2*np.sin(kap)
    return brentq(f, kap, PI/2, xtol=1e-16, rtol=1e-14)
def coef(Q, kap, beta, k):                       # r, sigma, eta, denominator of the bounds in Theorem 3.1
    r = np.sin((Q-kap)/2)/np.sin((Q+kap)/2); sg = np.sin((Q-kap)/2); w = beta-VSS-8*PI*k*k; eta = VS/w if w > 0 else np.inf
    return r, sg, eta, 1-r-4*sg*eta
def fabry(r, f): e = np.exp(1j*f); return e*(1-r*r)/(1-r*r*e*e)
def index_bounds(k, r0, A, kA, q=0., Q=None, ng=None):
    """proved bounds: (3.9) for n_a^2-n^2; at q = 0 also (3.11) for the group index. A = 1/alpha, kA = k|A'|. If Q, ng are None they are bounded by iteration."""
    b0 = A-4*PI/3; n = np.sqrt(1+4*PI/b0); ngL = n+2*PI*kA/b0**2/n; Qx = Q if Q is not None else 1.02*n*k; g = ng if ng is not None else 1.05*ngL
    for _ in range(1 if Q is not None else 60):
        D = 4.9*r0**2+(C1*k*k+C3*q*q)/r0+VDD*Qx**2
        if D >= b0: return None
        Th = (Qx**2+k*k)/6; d2 = (n*n-1)*(D+b0*Th)/(b0-D); Y = Th/2
        if d2 >= n*n: return None
        nm = np.sqrt(n*n-d2); dn = n-nm
        Tp = k*k/3/(1-Y)+k*(Qx*max(1, abs(g))+k)/6/(1-Y)**2; bm, bp = b0-D, b0+D
        P = 2.0006*C1*k*k/r0+W*k*k*Qx**2+2*VDD*k*Qx*abs(g)
        dg = dn+2*PI/nm*(Tp/bm+kA*max((1+Th)/bm**2-1/b0**2, 1/b0**2-(1-Th)/bp**2)+(1+Th)*P/bm**2)+2*PI*kA/b0**2*dn/(n*nm)
        if Q is None: Qx, g = (n+dn)*k, ngL+dg
    return d2, dn, dg, n, ngL
if __name__ == '__main__':
    for r0 in (0.1, 0.05):
        L = Lat(r0); J0 = L.J(0., 0., 0.); print('r0 %.2f  K0(0,0) %.6f  (J0-4pi/3)/r0^2 = %.4f' % (r0, L.K0(0., 0.), (J0-4*PI/3)/r0**2))
    print('    k   n^2   q/k     M   |T|      error of (3.4)  error/k   error with n instead of n_a   n_a-n   |T|^2+|R|^2-1')
    for n2 in (1.77, 2.25, 5.76, 9.0):
        ainv = 4*PI/(n2-1)+4*PI/3
        for k, sn, M in ((0.1, 0, 50), (0.02, 0, 50), (0.02, 0, 400), (0.004, 0, 400), (0.02, 0.6, 400), (0.02, 0.9, 300)):
            q = k*sn; T, R, p, I = solve(L, ainv, k, q, M); Q = bloch(ainv, k, q, I); kap = I['kap']; Te = T*np.exp(1j*kap*M); r = coef(Q, kap, 9., k)[0]; Qn = np.sqrt(n2*k*k-q*q)
            print('%6.3f %5.2f %5.2f %5d %8.5f   %.3e       %.3f     %.3e                  %+.2e  %.0e' % (k, n2, sn, M, abs(T), abs(Te-fabry(r, Q*M)), abs(Te-fabry(r, Q*M))/k, abs(Te-fabry((Qn-kap)/(Qn+kap), Qn*M)), np.hypot(Q, q)/k-np.sqrt(n2), abs(T)**2+abs(R)**2-1))
    print('RESULT ok, mem %.0f MB' % mem())
