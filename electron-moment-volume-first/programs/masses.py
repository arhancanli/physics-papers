"""Rest energy, inertial mass and the two lowest levels at first order in alpha for two kinds of cut-off (Proposition 3; floating point and exact algebra).
usage: python -B masses.py"""
import numpy as np
from common import Tests
from jets import *
T = Tests(); pi = np.pi; L = np.longdouble
# (1) exact algebra: densities r'(k), t'(k) from the integrand I(p,k)
r1 = lambda k, w: 1/w+k-k**2/w; t1 = lambda k, w: w-k-2/w+Q(5, 3)/w**3-2/w**5; bad = [0, 0, 0]
for y in points:
    k, w = kw(y); d = density(k, w).a; bad[0] += half(d[0]) != r1(k, w); bad[1] += 2*half(d[2]) != t1(k, w)
    K = J(k, 1); V = (J(w*w, 2*k, 1)).sqrt(w); i = V.inv(); prim = K*K*K*i*i*i*Q(2, 3)-K*i*Q(1, 3); bad[2] += prim.a[1][0] != r1(k, w)+t1(k, w)
T.test('density of the rest shift r', bad[0] == 0); T.test('density of the curvature t', bad[1] == 0); k, w = kw(Q(10**8))
T.test('r + t = 1/(3 pi) for a cut-off in the photon momentum', bad[2] == 0 and abs(2*k**3/(3*w**3)-k/(3*w)-Q(1, 3)) < Q(1, 10**12))
lin = density(k, w).a[1]; T.test('surface term between the two kinds of cut-off is -4/(3 pi)', abs(2*half([Q(0)]+lin)*k**0+Q(4, 3)) < Q(1, 10**6), 'so r + t = -1/pi for a cut-off in the electron energy')
# (2) numbers
def step(t): t = np.clip(t, 1e-9, 1-1e-9); a = np.exp(-1/t); d = np.exp(-1/(1-t)); return a/(a+d)
xc, wc = np.polynomial.legendre.leggauss(24); xg, wg = np.polynomial.legendre.leggauss(12)
def e(p, photon=None, electron=None):
    ed = np.linspace(np.log(1e-8), np.log(photon if photon else 1e5), 180); k = np.exp(((ed[:-1, None]+ed[1:, None])/2+(ed[1]-ed[0])/2*xg)).ravel().astype(L); w = np.tile(wg, 179)*(ed[1]-ed[0])/2*k
    k = k[:, None]; c = xc.astype(L)[None, :]; E = np.sqrt(1+L(p)**2); W = np.sqrt(1+p*p-2*p*k*c+k*k); x = p*k*c; d = (k+W)**2-E*E
    ch = 1. if electron is None else step(((2*electron-W)/electron).astype(float)); t = -(2*pi/k)*(2*E+(1+k/W)*(2*p*p*(1-c*c)-2*p*p+2*x-2)/E)/d+2*pi/k**2*(p*p-x+1)/(W*E)
    return ((ch*t)@(wc/2)*k[:, 0]**2*w).sum()/(2*pi*pi)
def rt(**a): h = L(.02); e0 = e(L(0), **a); d = lambda h: (2*(e(h, **a)-e0))/h**2; return float(e0+(4*d(h/2)-d(h))/3)
def low(G):   # slope of the lowest level, electron cut-off step((2G-W)/G), by differences in u = W^2
    ed = np.linspace(np.log(1e-6), np.log(3*G+3), 160); k = np.exp(((ed[:-1, None]+ed[1:, None])/2+(ed[1]-ed[0])/2*xg)).ravel(); q = np.tile(wg, 159)*(ed[1]-ed[0])/2*k; u = 1+k*k
    W = np.sqrt; z = lambda u: step((2*G-W(u))/G) if G else 1.; h = lambda u: z(u)/(W(u)*((W(u)+k)**2-1)); g = lambda u: z(u)/W(u); d = 1e-3*k*np.minimum(1, k)
    d1 = lambda f: (8*(f(u+d)-f(u-d))-(f(u+2*d)-f(u-2*d)))/(12*d); d2 = lambda f: (16*(f(u+d)+f(u-d))-(f(u+2*d)+f(u-2*d))-30*f(u))/(12*d*d)
    return (q*k*k*(2/3*d2(g)+4/3*k*k*d2(h)+8/3*d1(h))).sum()/pi
W = lambda l: np.sqrt(1+l*l); s = lambda l: (l**3/(3*W(l)**3)-l/(2*W(l))-l*(W(l)-l)/6)/pi; rtc = lambda l: (2*l**3/(3*W(l)**3)-l/(3*W(l)))/pi
print('kind of cut-off, size: lowest level gives, rest-energy magneton gives (units alpha/(2 pi))'); dat = []
for l in (5., 20., 80.): num = rt(photon=l); print(f'photon {l}: {-4*pi*s(l):.4f} {-4*pi*s(l)+2*pi*num:.4f}'); T.test('closed form of r + t', abs(num-rtc(l)) < 2e-4)
for g in (1., 1.5, 2., 3., 4., 6., 8., 12., 20., 40., 80.): lo = -4*pi*low(g); dat.append((g, lo, lo+2*pi*rt(electron=g))); print('electron %g: %.4f %.4f' % dat[-1])
T.test('lowest level tends to 1 for both kinds', abs(-4*pi*s(80.)-1) < 1e-3 and abs(dat[-1][1]-1) < 1e-3); T.test('rest energy gives 5/3 and -1', abs(-4*pi*s(80.)+2*pi*rtc(80.)-5/3) < 1e-3 and abs(dat[-1][2]+1) < 2e-3)
T.control('rest energy taken for the inertial mass, photon cut-off', abs(-4*pi*s(80.)+2*pi*rtc(80.)-1) > .5); T.control('rest energy taken for the inertial mass, electron cut-off', abs(dat[-1][2]-1) > 1.5)
# (3) second level (spin up) by diagonalisation of D - alpha.k on single shells against t'(k) - s'(k)
s0 = np.eye(2); sx = np.array([[0, 1], [1, 0]], complex); sY = np.array([[0, -1j], [1j, 0]]); sz = np.diag([1., -1]).astype(complex); al = [np.kron(sx, q) for q in (sx, sY, sz)]; be = np.kron(sz, s0)
def shell(b, k, level, ng=8):
    xi = k*k/2/b; N = int(xi+9*np.sqrt(xi)+30); an = np.diag(np.sqrt(np.arange(1, N)), 1); rr = np.sqrt(b/2); one = np.eye(N)
    base = np.kron(rr*(an+an.T), al[0])+np.kron(-1j*rr*(an-an.T), al[1])+np.kron(one, be); E = 1. if level == 0 else np.sqrt(1+2*b)
    psi = np.zeros(24, complex); psi[level] = 1; bs = base[:24, :24]; psi = bs@psi+E*psi; psi /= np.linalg.norm(psi); assert np.linalg.norm(bs@psi-E*psi) < 1e-10
    psi = np.concatenate([psi, np.zeros(4*N-24)]); x, wt = np.polynomial.legendre.leggauss(2*ng); tot = 0
    for cc, ww in zip(x[ng:], wt[ng:]):
        kp, kz = k*np.sqrt(1-cc*cc), k*cc; ex, V = np.linalg.eigh(base-kp*np.kron(one, al[0])-kz*np.kron(one, al[2])); Vh = V.conj().T; ea = np.array([0, 1., 0]); eb = np.cross(np.array([kp, 0, kz])/k, ea); t = 0
        for q in (ea, eb): am = abs(Vh@(np.kron(one, sum(q[i]*al[i] for i in range(3)))@psi))**2; t -= (2*pi/k)*(np.sum(am[ex > 0]/(k+ex[ex > 0]-E))-np.sum(am[ex < 0]/(k-ex[ex < 0]+E)))
        tot += 2*ww*(t+(2*pi/k**2)*np.sum(abs(Vh@psi)**2*np.sign(ex)))
    return tot*2*pi*k*k/(2*pi)**3
for k0 in (.8, 1.5):
    q = W(k0); r0 = (1/q+k0-k0*k0/q)/pi; t0 = (q-k0-2/q+5/(3*q**3)-2/q**5)/pi; s1 = (k0**2/q**5-1/(2*q**3)+(k0-q)/3+1/(6*q))/pi; v = []
    for lev in (0, 1): g = [(shell(b, k0, lev)-r0)/b for b in (.04, .02)]; v.append(2*g[1]-g[0])
    T.test(f'levels on the shell k={k0}', abs(v[0]-s1) < 2e-3 and abs(v[1]-t0+s1) < 6e-3, 'lowest %.4f (%.4f), second %.4f (%.4f)' % (v[0], s1, v[1], t0-s1))
T.end()
