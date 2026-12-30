# b3: third model (program 3 of Section 8), written by an AI system that checked the paper: no discretised continuum and no time steps. Two bound states (the level and a neighbour at the true gap 0.069)
# and two true continua (electron: total energy -1+E, 0<E<1; photon: -9/8+k, 0<k<1); all couplings of finite rank (Chebyshev form factors), so the resolvent is an 8 x 8 matrix
# in closed form. Couplings lam and g=sqrt(theta) lam; on the shell 2 pi v^2 = rates of 1s2p^2 2D. Exact yields for t -> infinity, survival amplitude, line width.
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss; guard()
import numpy as np
GA, GR = 4.51898127e-3, (2 / 3)**8
EA, ER, E0 = -1.0, -9 / 8, -0.75                 # thresholds of the two continua, level
def U(n, x): return np.sin((n + 1) * np.arccos(x)) / np.sqrt(1 - x * x)
def w(x): return np.sqrt(np.maximum(1 - x * x, 0)) * 2 / np.pi     # orthonormal weight for U_n on [-1,1]
def C(n, z):  # int w U_n/(z-x) dx = 2 (z - sqrt(z^2-1))^(n+1), boundary value from above
    s = np.sqrt(z - 1 + 0j) * np.sqrt(z + 1 + 0j); return 2 * (z - s)**(n + 1)
def prod(m, n): return range(abs(m - n), m + n + 1, 2)              # U_m U_n = sum U_k
class Model:
    # basis: 0 phi, 1 b, 2..4 electron form factors U0..U2, 5..7 photon form factors U0..U2, all orthonormal
    def __init__(s, lam, theta, gap=0.0694, auger=1.0, light=1.0, seed=0):
        s.lam, s.th, s.g, s.gap = lam, theta, np.sqrt(theta) * lam, gap
        xa, xr = 2 * (E0 - EA) - 1, 2 * (E0 - ER) - 1               # E = threshold + (1+x)/2, density in E is 2 w
        r = np.random.default_rng(seed); c = np.array([1, .5, -.4])
        fa = lambda c: abs(sum(c[n] * U(n, xa) for n in range(3))) * np.sqrt(2 * w(xa)); fr = lambda c: abs(sum(c[n] * U(n, xr) for n in range(3))) * np.sqrt(2 * w(xr))
        va = c * np.sqrt(GA / 2 / np.pi) / fa(c) * auger; vr = np.array([1, .6, .2]); vr = vr * np.sqrt(GR / 2 / np.pi) / fr(vr) * light
        M = np.zeros((8, 8)); L = lam
        M[0, 2:5] = L * va; M[0, 5:8] = s.g * vr; M[0, 1] = L * .04
        M[1, 2:5] = L * np.array([.03, -.02, .04]); M[1, 5:8] = s.g * np.array([.05, .03, -.06]) * light
        A = r.normal(size=(3, 3)); M[2:5, 2:5] = L * .3 * (A + A.T) / 2     # first-order interaction of the running electron with the ion
        B = r.normal(size=(3, 3)); M[5:8, 5:8] = L * .2 * (B + B.T) / 2     # same in the photon channel
        M[2:5, 5:8] = s.g * .1 * r.normal(size=(3, 3)) * light             # electron channel -> photon channel
        s.M = np.triu(M) + np.triu(M, 1).T
    def T(s, E):
        E = np.asarray(E, float); Q = np.zeros(E.shape + (8, 8), complex)
        Q[..., 0, 0] = 1 / (E - E0); Q[..., 1, 1] = 1 / (E - E0 - s.gap)
        for off, th in ((2, EA), (5, ER)):
            z = 2 * (E - th) - 1; c = [C(n, z) for n in range(5)]   # dE' = dx/2, 1/(E-E') = 2/(z-x)
            for m in range(3):
                for n in range(3): Q[..., off + m, off + n] = 2 * sum(c[k] for k in prod(m, n))
        I = np.eye(8); return s.M @ np.linalg.inv(I - Q @ s.M)
    def out(s, E):  # in pieces of 400 energies (memory: HOLD allows 100 MB)
        p = [s.out1(E[i:i + 400]) for i in range(0, len(E), 400)]
        rss(200)
        return [np.concatenate(x) for x in zip(*p)]
    def out1(s, E):  # densities of the outgoing states, A and R, and the spectral density of phi
        T = s.T(E); q = 1 / (E - E0); d = []
        for off, th in ((2, EA), (5, ER)):
            x = 2 * (E - th) - 1; ok = np.abs(x) < 1; xx = np.where(ok, x, 0.)
            f = np.stack([U(n, xx) for n in range(3)], -1) * np.sqrt(2 * w(xx))[..., None] * ok[..., None]
            d.append(np.abs(np.einsum("...i,...i->...", f, T[..., off:off + 3, 0]) * q)**2)
        G = q + q * q * T[..., 0, 0]; return d[0], d[1], -G.imag / np.pi
def grid(m, peaks, width):
    pts = {ER + 1e-13, EA, EA + 1, ER + 1}
    for p, wd in peaks:
        for j in range(-6, 44):
            h = wd * 2.0**j
            if h < 1.2: pts |= {p - h, p + h}
        pts.add(p)
    pts = np.array(sorted(x for x in pts if ER < x < EA + 1)); x, g = np.polynomial.legendre.leggauss(16)
    a, b = pts[:-1, None], pts[1:, None]; return ((a + b) / 2 + (b - a) / 2 * x).ravel(), ((b - a) / 2 * g).ravel()
def run(lam, theta, **k):
    m = Model(lam, theta, **k); e = (np.linspace(-3, 3, 6000) * .5 + 1.7e-5) * lam**2 + E0
    for _ in range(3):
        rho = m.out(e)[2]; p = e[np.argmax(rho)]; h = (e[-1] - e[0]) / 40; e = np.linspace(p - h, p + h, 2000)
    pk = [(p, lam**2 * (GA + theta * GR) + 1e-14), (E0 + m.gap, lam**2 * .01)]
    if m.gap == 0: pk = [(E0 + x, lam**2 * .01) for x in np.linspace(-1.5, 1.5, 13) * lam * .04] + [(E0 + sg * lam * .04 + y * lam**2, lam**2 * .001) for sg in (1, -1) for y in np.linspace(-.3, .3, 25)]
    E, W = grid(m, pk, None); a, r, rho = m.out(E); G = (GA * k.get("auger", 1)**2 + theta * GR * k.get("light", 1)**2)
    surv = [abs(np.sum(W * rho * np.exp(-1j * (E - p) * t / (lam**2 * G)))) if G > 0 else 1 for t in (.5, 1., 2.)]
    e = p + np.linspace(-4, 4, 4000) * lam**2 * G; y = m.out(e)[1]; y = e[y > y.max() / 2]
    return np.sum(W * a), np.sum(W * r), np.sum(W * rho), surv, (y[-1] - y[0]) / lam**2 if k.get("light", 1) and len(y) else 0, G
print("theta* = Gamma_A/Gamma_R = %.6f; Z_* = %.4f" % (GA / GR, (GA / GR)**.25 * 137.035999**.75))
for th in (GA / GR, 0.03, 0.6):
    f = th / (th + GA / GR); print("theta=%.4f formula yield %.5f" % (th, f))
    for Z in (10, 23.37, 50, 100, 300, 1000, 10000):
        D = [run(1 / Z, th, seed=s) for s in range(4)]
        a, r, n, sv, lw, G = D[0]
        print("  1/lam=%-7g P(electron)=%.5f P(photon)=%.5f sum-1=%.1e | yield-formula (4 random interiors): %s | survival-exp(-T): %s | X-ray line width/Gamma %.4f" % (Z, a, r, a + r - 1, " ".join("%+.4f" % (d[1] - f) for d in D), " ".join("%+.4f" % (x * x - np.exp(-t)) for x, t in zip(sv, (.5, 1, 2))), lw / G), flush=True)
th = GA / GR
print("CONTROLS at theta = theta*, 1/lam = 300 (formula with both ways: yield .5, width Gamma):")
a, r, n, sv, lw, G = run(1 / 300, th, auger=0.0); print("  no direct Auger amplitude: P(photon)=%.5f (formula with both FAILS by %.3f; one-way formula 1), width/Gamma_R theta %.4f" % (r, r - .5, lw / (th * GR)))
a, r, n, sv, lw, G = run(1 / 300, th, light=0.0); print("  light switched off:        P(photon)=%.5f P(electron)=%.5f (formula with both FAILS by %.3f)" % (r, a, r - .5))
a, r, n, sv, lw, G = run(1 / 300, th); print("  both on: X-ray line width divided by its OWN rate %.4f (hypothesis 'own rate' = 1 FAILS); survival at T=1 minus exp(-own rate) %+.3f" % (lw / (th * GR), sv[1]**2 - np.exp(-.5)))
a, r, n, sv, lw, G = run(1 / 300, th, gap=0.0); print("  neighbour moved onto the shell (gap 0): P(photon)=%.4f, survival at T=1 minus exp(-1) %+.3f: formula FAILS" % (r, sv[1]**2 - np.exp(-1)))
rss(200); print("RESULT b3 done")
