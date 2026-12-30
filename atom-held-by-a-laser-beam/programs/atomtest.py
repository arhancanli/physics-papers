# Tests of the lemmas on the frozen hydrogen atom (floating point): (a) polarisability by closed series, (b) exact dressed state T_n for a linearly polarised homogeneous field against the crude bounds of bound.py,
# (c) Lemma 4.1 (weighted resolvent), gradient estimate, for random functions, (d) hyperpolarisability from V_4.
import numpy as np, sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard
guard()
import bound
from numpy.polynomial.laguerre import laggauss
from scipy.special import eval_genlaguerre, gammaln
om = 45.5633525291/1064*(1+1/float(bound.RATIO))
def alpha_series(om, nmax=60):
    s = 0
    for sg in (1, -1):
        ka = math.sqrt(1-2*sg*om); p = 1+ka; x = (1-ka)/p
        for n in range(nmax):
            c = math.exp(gammaln(n+4)-gammaln(n+1)); I = c*p**-5*((n+4)*x**n-(n*x**(n-1) if n else 0)); s += 4/3*I*I/((ka*(n+2)-1)*(2*ka)**-4*c)
    return s
print('alpha(0) = %.10f (4.5), alpha(omega) = %.10f a^3' % (alpha_series(1e-9), alpha_series(om)))
# radial basis: orthonormal r^l e^{-lam r} L_n^{2l+2}(2 lam r), measure r^2 dr
lam, NB, Lm = 0.8, 45, 8
xg, wg = laggauss(170); r = xg/(2*lam); wr = np.exp(np.log(wg)+xg)/(2*lam)*r*r
B = []; H = []; dB = []
for l in range(Lm+1):
    b = np.array([np.exp(l*np.log(2*lam*r)-lam*r+1.5*math.log(2*lam)+.5*(gammaln(n+1)-gammaln(n+2*l+3)))*eval_genlaguerre(n, 2*l+2, 2*lam*r) for n in range(NB)])
    db = np.array([(l/r-lam)*b[n]-(2*lam*np.exp(l*np.log(2*lam*r)-lam*r+1.5*math.log(2*lam)+.5*(gammaln(n+1)-gammaln(n+2*l+3)))*eval_genlaguerre(n-1, 2*l+3, 2*lam*r) if n else 0) for n in range(NB)])
    B.append(b); dB.append(db)
    H.append((db*wr)@db.T/2+(b*wr*(l*(l+1)/2/r**2-1/r+.5))@b.T)
u = 2*np.exp(-r); u0 = (B[0]*wr)@u; print('norm of u in the basis: 1 - %.1e, <u|h_c|u> = %.1e' % (1-u0@u0, u0@H[0]@u0))
al = lambda l: (l+1)/math.sqrt((2*l+1)*(2*l+3))
Zr = [(B[l]*wr*r)@B[l+1].T*al(l) for l in range(Lm)]
def z(f): return [sum(([Zr[l-1].T@f[l-1]] if l else [])+([Zr[l]@f[l+1]] if l < Lm else []), np.zeros(NB)) for l in range(Lm+1)]
def solve(f, m, tau):
    g = []
    for l in range(Lm+1):
        A = H[l]-m*om*np.eye(NB); y = -f[l]
        if l == 0:
            y = y-u0*(u0@y); g0 = np.linalg.solve(A+10*np.outer(u0, u0), y); g0 -= u0*(u0@g0); g.append(g0+(tau if m == 0 else (u0@f[0])/(m*om))*u0)
        else: g.append(np.linalg.solve(A, y))
    return g
dot = lambda f, g: sum(a@b for a, b in zip(f, g)); zero = lambda: [np.zeros(NB) for _ in range(Lm+1)]
N = 7; T = [{0: [u0.copy()]+[np.zeros(NB)]*Lm}]; V = [0]*(N+1)
for n in range(1, N+1):       # field strength 1, W = z cos(om t)
    Y = {}
    for m in range(-n, n+1):
        y = zero()
        for mm in (m-1, m+1):
            if mm in T[n-1]: y = [a+b/2 for a, b in zip(y, z(T[n-1][mm]))]
        for j in range(2, n):
            if m in T[n-j]: y = [a-b*V[j] for a, b in zip(y, T[n-j][m])]
        Y[m] = y
    V[n] = u0@Y[0][0]; tau = -.5*sum(dot(T[j][m], T[n-j][m]) for j in range(1, n) for m in T[j] if m in T[n-j])
    T.append({m: solve(Y[m], m, tau) for m in Y if (m-n) % 2 == 0})
cut = r < 45       # beyond, rounding errors times e^{br}
nrm = lambda f, b=0: math.sqrt(sum(((c@B[l])**2*wr*np.exp(2*b*r))[cut].sum() for l, c in enumerate(f)))
F = 4.38e-5; be = [0.3307, 0.2844, 0.188, 0.153, 0.1226, 0.0841, 0.0597]; R = bound.run(bound.Fl, F, om, 7, 4, be, 4.6, spin=False)
print('V_2 = %.8f F^2 (-alpha/4 = %.8f);  V_4 = %.3f F^4;  V_6 = %.3e F^6; V_4 at omega -> 0 should be -(gamma/64) with gamma(0) = 1333.125: %.3f' % (V[2], -alpha_series(om)/4, V[4], V[6], -1333.125/64*1))
print(' n   exact weighted norm sum_m |e^{b_n r}T_n| (F^n)    bound of program 1 / F^n     ratio')
for n in range(1, 8):
    ex = sum(nrm(T[n][m], be[n-1]) for m in T[n]); bo = sum(R['t'][n].values())/F**n; print(' %d   %.4e   %.4e   %.3f   (unweighted %.3e)' % (n, ex, bo, ex/bo, sum(nrm(T[n][m]) for m in T[n])))
# (c) Lemma 4.1 for random g = sum of c r^(l+n) e^{-mu r}, g orthogonal to u, f = (h_c - m om) g exactly
rng = np.random.default_rng(5); worst = 0; wgr = 0; tested = 0; x, wx = laggauss(120)
for trial in range(3000):
    m = int(rng.integers(-7, 8)); b = rng.uniform(0, .33); den = 3/8*(((1+b)/(1+b/2)**2)**3)-b*b/2-m*om
    if den <= .002: continue
    l = int(rng.integers(0, 3)); K = 4; mu = rng.uniform(b+.08, 1.6, K); nn = rng.integers(0, 4, K); c = rng.normal(size=K); rr = x/(2*(mu.min()-b)); ww = np.exp(np.log(wx)+x)/(2*(mu.min()-b))*rr**2
    if rng.random() < .5: mu[0] = 1+b if rng.random() < .5 else 1-b*.9; nn[0] = 0
    if mu.min() < b+.05: continue
    def G(p, a): return rr**p*np.exp(-(a-b)*rr)          # every function carries the weight e^{br} in its exponent: no overflow
    parts = []
    for p, a in zip(l+nn, mu):
        g = G(p, a); g1 = p*G(p-1, a)-a*g if p else -a*g; g2 = (p*(p-1)*G(p-2, a) if p > 1 else 0)-2*a*(p*G(p-1, a) if p else 0)+a*a*g
        parts.append((g, g1, -.5*g2-g1/rr+(l*(l+1)/2/rr**2-1/rr+.5-m*om)*g))
    if l == 0:      # orthogonal to u: combine with u itself
        uu = 2*np.exp(-(1-b)*rr)
        ov = sum(ci*(pp[0]*uu*np.exp(-2*b*rr)*ww).sum() for ci, pp in zip(c, parts)); c = np.append(c, -ov); parts.append((uu, -uu, -m*om*uu))
    g, g1, f = [sum(ci*pp[i] for ci, pp in zip(c, parts)) for i in range(3)]; w2 = ww
    ng, nf, gr = math.sqrt((g*g*w2).sum()), math.sqrt((f*f*w2).sum()), math.sqrt(((g1**2+l*(l+1)*g**2/rr**2)*w2).sum())
    tested += 1; assert np.isfinite(ng*den/nf) and np.isfinite(gr), 'not a number'
    worst = max(worst, ng*den/nf); wgr = max(wgr, gr/(2*math.sqrt(ng*nf+(.5+b*b/2+m*om)*ng*ng)+b*ng))
print('Lemma 4.1: %d random functions tested; largest ratio |e^{br}g|/(c_m(b)|e^{br}f|) = %.3f (must be <= 1); gradient estimate: %.3f (<= 1)' % (tested, worst, wgr))
print('RESULT atomtest done')
