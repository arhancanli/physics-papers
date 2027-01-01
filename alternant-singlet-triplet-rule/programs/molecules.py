# PPP model with Ohno repulsion, off-site part multiplied by L: L = 0 Hubbard, L = 1 Ohno. Exact in the pi space. U = 11.13 eV, hopping -2.4 eV, all bonds 1.4 A.
import numpy as np, sys
from ed import *
b = 1.4; h = 3**.5/2
def poly(n, c=(0, 0), r=None, a0=0.):
    r = r or b/2/np.sin(np.pi/n); return [(c[0]+r*np.cos(a0+2*np.pi*k/n), c[1]+r*np.sin(a0+2*np.pi*k/n)) for k in range(n)]
def join(*P):
    X = []
    for p in sum(P, []):
        if all(np.hypot(p[0]-q[0], p[1]-q[1]) > .1 for q in X): X.append(p)
    return X
hx = lambda x: poly(6, (x, 0), None, np.pi/6)
mol = {'butadiene': [(k*b*h, (k%2)*b/2) for k in range(4)], 'hexatriene': [(k*b*h, (k%2)*b/2) for k in range(6)], 'octatetraene': [(k*b*h, (k%2)*b/2) for k in range(8)],
 'square cyclobutadiene': poly(4), 'benzene': hx(0), 'flat cyclooctatetraene': poly(8), 'benzocyclobutadiene': join(hx(0), [(b*h+b, b/2), (b*h+b, -b/2)]), 'naphthalene': join(hx(-b*h), hx(b*h)),
 'biphenylene': join(hx(-b*h-b/2), hx(b*h+b/2))}
def setup(X):
    X = np.array(X); R = np.linalg.norm(X[:, None]-X[None], axis=2); n = len(X); t = np.where(abs(R-b) < .05, -2.4, 0.); O = 11.13/np.sqrt(1+(R*11.13/14.397)**2); return t, 11.13*np.eye(n), O-11.13*np.eye(n)
def neutral(W):                                   # smallest and largest eigenvalue of W on charge patterns of total charge zero
    n = len(W); Q = np.linalg.qr(np.eye(n) - 1/n)[0][:, :n-1]; Q = np.linalg.svd(np.eye(n)-1/n)[0][:, :n-1]; w = np.linalg.eigvalsh(Q.T @ W @ Q); return w[0], w[-1]
def gap(t, W):
    n = len(t)//2; s = lowest(t, W, n, n, 2, True, 1e-8); a = lowest(t, W, n+1, n-1, 1, False, 1e-8)[0]; return s[1]-a, a-s[0], lowest(t, W, n+2, n-2, 1, False, 1e-8)[0]-a
if __name__ == '__main__':
    print('S1-T1 (eV) at L = 0, 0.5, 1 | T1-S0 at L = 1 | r = smallest/largest neutral eigenvalue of V at L = 1 | Lc: V loses positivity on neutral patterns; S1-T1 and T1-S0 just before it | first inversion | criterion C of the paper holds up to L')
    for name, X in mol.items():
        t, D, O = setup(X); n = len(X); g = [gap(t, D+L*O) for L in (0, .5, 1)]; w = neutral(D+O); k = -neutral(O)[0]; Lc = 11.13/k if k > 0 else 9.
        e = gap(t, D+.999*Lc*O); assert min(x[2] + 0 for x in g) > 0
        cross = 'none'
        if e[0] < 0:
            lo, hi = 1., .999*Lc
            for _ in range(14):
                m = (lo+hi)/2; lo, hi = (lo, m) if gap(t, D+m*O)[0] < 0 else (m, hi)
            w1 = neutral(D+hi*O); cross = 'L = %.3f, r = %.3f' % (hi, w1[0]/w1[1])
        hub = lambda d, u: lowest(t, d*np.eye(n), n//2, n//2, 2, True, 1e-8)[1] - lowest(t, u*np.eye(n), n//2+1, n//2-1, 1, False, 1e-8)[0]   # second level of even spin at repulsion d (not above the second singlet) minus lowest triplet at repulsion u
        lo, hi = 0., min(Lc, 1.5)
        for _ in range(8 if n < 10 else 5):
            m = (lo+hi)/2; lo, hi = (m, hi) if hub(*neutral(D+m*O)) >= 0 else (lo, m)
        print('%-24s %2d %6.2f %6.2f %6.2f | %5.2f | %.3f | %.3f %6.2f %5.2f | %s | %.2f%s' % (name, n, g[0][0], g[1][0], g[2][0], g[2][1], w[0]/w[1], Lc, e[0], e[1], cross, lo, '' if all(x[2] > x[0] for x in g) else '  (an even-spin level may be a quintet)'), flush=True)
    print(peak()); print('MOLECULES DONE')
