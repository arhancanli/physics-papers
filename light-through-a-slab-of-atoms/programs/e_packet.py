# The two statements in floating point after Theorem 3.5 (oblique packet).
# 1. Lateral wave vector (pi,0), r0 = 0.1: dipoles that alternate from chain to chain. Static matrix by sums over chains in space (Bessel function K_0) and, separately,
#    by sums over G; then the growth rate g of a motion without light: largest eigenvalue of K(k^2 = -g^2) equal to 1/alpha(i g) = (D^2+g^2)/b^2.
# 2. The size of the derivative of J(k,q,0) in q.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a_slab import *
from scipy.special import k0
def pairs(r0):                                   # w = u-u', both with density g: Gauss points in |u|^2/r0^2 and equal angles
    x, c = np.polynomial.legendre.leggauss(6); s = (x+1)/2; c = 3*(1-s)**2*c/2; t = 2*PI*np.arange(14)/14
    u = (r0*np.sqrt(s)[:, None]*np.exp(1j*t)[None]).ravel(); c = np.repeat(c/14, 14); return (u[:, None]-u[None]).ravel(), (c[:, None]*c[None]).ravel()
def chains(r0, q):                               # static field of the other atoms of the layer at the lateral vector (q,0)
    w, c = pairs(r0); f = np.zeros(len(w)); N = 60
    for j in [i for i in range(-N, N+1) if i]: X, Y = w.real, w.imag+j; R = np.hypot(X, Y); f += (3*Y*Y-R*R)/R**5
    f += 2/(N+.5)**2                             # rest of the chain nu = 0, where the terms are 2/j^3
    for nu in range(1, 8):
        for sg in (1, -1):
            for m in range(1, 8): f -= 4*np.cos(q*nu)*(2*PI*m)**2*k0(2*PI*m*np.abs(sg*nu+w.real))*np.cos(2*PI*m*w.imag)
    return float(np.sum(c*f))
class Alt:                                       # K_0 and v_d at the lateral vector (pi,0) and k^2 = -g^2 (all harmonics decay, G = 0 included)
    def __init__(s, L): s.L = L; s.W = np.hypot(L.gx+PI, L.gy); s.F = gh(s.W, L.r0)**2; s.f0 = float(gh(PI, L.r0))**2
    def row(s, g, D=6):
        L = s.L; S = np.sqrt(s.W**2+g*g); a = 2*PI*L.wt*s.F*(-g*g-L.gy**2)/S; S0 = np.sqrt(PI**2+g*g); a0 = -2*PI*s.f0*g*g/S0
        return [L.st+np.sum(a+L.wt*L.S0)+a0]+[np.sum(a*np.exp(-S*d))+a0*np.exp(-S0*d) for d in range(1, D+1)]
    def top(s, g, M):
        r = s.row(g); d = np.abs(np.subtract.outer(np.arange(M), np.arange(M))); return np.linalg.eigvalsh(np.where(d <= 6, np.array(r)[np.minimum(d, 6)], 0.))[-1]
bad = 0; r0 = 0.1; L = Lat(r0, 40.); A = Alt(L); r = A.row(0.); c = chains(r0, PI); c0 = chains(r0, 0.)
print('r0 0.10, static field of the own layer: at (0,0) chains %.5f, other method %.5f ; at (pi,0) chains %.5f, sum over G %.5f' % (c0, L.st, c, r[0])); bad += abs(c-r[0]) > 1e-3 or abs(c0-L.st) > 1e-3
inf = c+2*sum((-1)**d*r[d] for d in range(1, 7)); print('largest static value for infinitely many layers %.4f' % inf); bad += abs(inf-5.372) > 2e-3
D = 0.2; al = 1/5.3; b2 = al*D*D; om = 0.01; ainv = (D*D-om*om)/b2; I = solve(L, ainv, om, 0., 8)[3]; Q = bloch(ainv, om, 0., I); beta = ainv-I['K0']; den = coef(Q, om, beta, om)[3]
print('atoms with alpha(0) = 1/5.3 and resonance at 0.2: at omega = 0.01, q = 0: beta %.4f (>= 0.7), 1-r-4 sigma eta %.3f (> 0)' % (beta, den)); bad += beta < 0.7 or den <= 0
for M in (1, 4, 8, 100):
    t = A.top(0., M); g = brentq(lambda g: A.top(g, M)-(D*D+g*g)/b2, 0., 1.) if t > 1/al else 0.
    print('  M %3d: largest static eigenvalue %.4f (limit 5.3), growth rate %.4f' % (M, t, g)); bad += (M >= 4) != (g > 0)
del A; m = 0
for r0 in (0.035, 0.05, 0.07, 0.1):
    L = Lat(r0, 40.)
    for k in (0.01, 0.05, 0.1):
        for f in (0.1, 0.4, 0.7, 0.99): q = f*k; h = 1e-3*k; m = max(m, abs(L.J(k, q+h*.5, 0.)-L.J(k, q-h*.5, 0.))/h*r0/q)
print('largest |d_q J(k,q,0)| r0/q for r0 = 0.035, 0.05, 0.07, 0.1: %.4f (paper: 0.04)' % m); bad += m > 0.04
print('RESULT %s, mem %.0f MB' % ('ok' if not bad else 'BAD', mem()))
