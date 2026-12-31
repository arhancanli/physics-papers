"""ESTIMATES (floating point, no proof): size of the admissible coupling with the constants of the proof. |w| is computed numerically at kappa = 1/2, Lambda = 4 (b = 0,
infinite volume) and scaled like kappa^-2; |S| and the density d are computed for each case; the factor R is taken out of the norms.   usage: python -B size.py"""
import numpy as np
from common import Tests, peak
from coefficient2 import step, rho, slim, coef, grid
gl = lambda n, a, b: (lambda x, w: (a+(b-a)*(x+1)/2, w*(b-a)/2))(*np.polynomial.legendre.leggauss(n)); T = Tests(); pi = np.pi
def wnorm(kap, Lam):   # 4 sum_ij int dt int dx |w_ij| e^{a t} + 2 int |v|
    a = kap/2; st = lambda x: step(x); r0 = lambda k: st((k-kap)/kap)*st((Lam-k)/(Lam/2)); k, q = gl(700, kap, Lam); r, wr = gl(1200, 0, 60/kap); x = np.maximum(np.outer(r, k), 1e-9)
    j0 = np.sin(x)/x; j2 = np.where(x < 1e-2, x*x/15, 3*(j0-np.cos(x))/x**2-j0); n = np.random.default_rng(1).normal(size=(200, 3)); n /= np.linalg.norm(n, axis=1)[:, None]; nn = n[:, :, None]*n[:, None, :]
    def wt(t):
        m = q*k*k/(2*pi**2)*r0(k)**2*2*pi/k*np.exp(-(k-a)*t); A, B = j0@m*2/3-j2@m/3, j2@m; an = np.array([abs(np.eye(3)*u+nn*v).sum((1, 2)).mean() for u, v in zip(A[::4], B[::4])]); return (wr*4*pi*r*r*np.interp(r, r[::4], an)).sum()
    g = np.geomspace(1e-2, 80, 30); f = np.array([wt(t) for t in g]); m = q*k*k/(2*pi**2)*r0(k)**2*4*pi/k**2; return 4*(np.trapezoid(f*g, np.log(g))+f[0]*g[0])+2*(wr*4*pi*r*r*abs(j0@m)).sum()
def Sd(kap, Lam):
    K = 5*Lam; a = kap/2; eps = a/4; nu = 1-eps; ch = lambda W: step((K-W)/Lam)
    def f(t):
        km = min(np.sqrt(K*K-1), np.sqrt((1+45/t)**2-1)); k, w = gl(700, 0, km); W = np.sqrt(1+k*k); r, wr = gl(700, 1e-6, 10+7*np.sqrt(t)); m = w*k*k/(2*pi**2)*ch(W)**2*np.exp(-t*(W-1))*.5
        x = np.outer(r, k); j0 = np.sin(x)/x; j1 = np.where(x < 1e-3, x/3, (j0-np.cos(x))/x); return (wr*4*pi*r*r*(abs(j0@m)+abs(j0@(m/W))+2**.5*abs(j1@(m*k/W)))).sum()
    g = np.geomspace(1e-3, 60/eps, 50); F = np.array([f(t) for t in g]); I = lambda q: np.trapezoid(F*np.exp(-q*g)*g, np.log(g))+F[0]*g[0]
    k, w = gl(900, 0, K); return I(eps)+I(1+nu-a), (w*k*k/(2*pi**2)*ch(np.sqrt(1+k*k))**2).sum()
w0 = wnorm(.5, 4.); print(f'|w| at (1/2, 4): {w0:.4g}'); al = []
for kap, Lam, b in ((.5, 4., .25), (.1, 10., .01), (.01, 10., .003), (.001, 30., .0003)):
    s, d = Sd(kap, Lam); eps = kap/8; tau = 4*np.log(2)/kap; w = w0*(.5/kap)**2; ac = 1/(2916*64*w*s*d); C3 = 4*16*w*d/eps; r = min(np.sqrt(1+2*b)-1, kap/2)/8; az = min(ac, tau*r/(48*C3))
    k, q = grid(kap, Lam, .05); W = np.sqrt(1+k*k); e2 = (q*rho(k, kap, Lam)**2*k*k/(2*pi**2)*2*pi*(1/(k*k*W)+2/(W*((W+k)**2-1)))).sum()
    acc = az**2*e2/(2*12*C3*az/tau); c = coef(kap, Lam, b); a0 = min(ac, tau*kap/16/(48*C3)); ag = b*abs(c)/(2*pi)*tau/(48*C3*(1/az+1/a0)); al.append((az, c, acc, ag))
    # ag: error bound of the difference quotient, (2/b) times the sum of the bounds at the fields b and 0, below the first-order term alpha |G|, G = c/(2 pi)
    print(f'kappa={kap} Lambda={Lam} b={b}: |S|={s:.3g} density={d:.3g}: expansion converges for alpha below about {az:.0e}; error bound below alpha e_2 (e_2 = {e2:.2f}) only for alpha below about {acc:.0e}; error bound of g/2 below its first-order term only for alpha below about {ag:.0e}; coefficient at this b {c:.3f}, b -> 0 {slim(kap, Lam):.3f}', flush=True); peak()
T.test('orders of magnitude quoted in the paper', 1e-12 < al[0][0] < 3e-12 and 5e-19 < al[2][0] < 3e-18 and al[0][1] < 0 and abs(al[2][1]-1) < .05 and 5e-22 < al[0][2] < 2e-21 and 5e-32 < al[2][2] < 9e-32 and all(x[3] < x[2]/100 for x in al)); T.control('alpha = 1/137 inside the domain of the proof', all(a[0] < 1/137 for a in al)); T.end()
