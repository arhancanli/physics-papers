"""Hydrogen 3s-2p-1s with electron spin and proton spin: explicit 12 x 12 matrices of 2p, sums over both cones, best CHSH value by singular values and by free search."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard()
import math, numpy as np
from fractions import Fraction as Fr
s = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1., -1]).astype(complex)]; i2 = np.eye(2)
ep = np.zeros((3, 3, 3))
for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)): ep[i, j, k] = 1; ep[i, k, j] = -1
k3 = lambda a, b, c: np.kron(np.kron(a, b), c)
L = [k3(-1j*ep[k], i2, i2) for k in range(3)]; Se = [k3(np.eye(3), x/2, i2) for x in s]; Sp = [k3(np.eye(3), i2, x/2) for x in s]
P32 = (sum(a@b for a, b in zip(L, Se))+np.eye(12))/1.5; P12 = np.eye(12)-P32; IJ = sum(a@(b+c) for a, b, c in zip(Sp, L, Se))
def ex(H, t): e, U = np.linalg.eigh(H); return (U*np.exp(-1j*e*t))@U.conj().T
def channel(fam):                                         # (1/4) sum over spins of conj(K_{l'i'}) K_{li}; fam = list of (weight, K)
    R = np.zeros((3, 3, 3, 3), complex)
    for w, K in fam: B = K.reshape(3, 4, 3, 4); R += w*np.einsum('lsit,mskt->mkli', B, B.conj())/4
    return R
def shortest(n, z): v = np.cross(z, n); c = z@n; K = np.array([[0, -v[2], v[1]], [v[2], 0, -v[0]], [-v[1], v[0], 0]]); return np.eye(3)+K+K@K/(1+c)
def cone(chi, sg, nm=6, nf=8):
    x, g = np.polynomial.legendre.leggauss(nm); m0 = math.cos(chi); mu = (1+m0)/2+(1-m0)/2*x; o = np.zeros((4, 3, 3), complex)
    for a in range(nm):
        for b in range(nf):
            f = 2*math.pi*b/nf; r = math.sqrt(1-mu[a]**2); R = shortest(np.array([r*math.cos(f), r*math.sin(f), sg*mu[a]]), np.array([0, 0, float(sg)]))[:, :2]
            for q, p in enumerate([i2]+s): o[q] += g[a]/2/nf*(R@p@R.T)
    return o
def corr(R, chi): return np.einsum('mkli,pki,qml->pq', R, cone(chi, 1), cone(chi, -1)).real
def best(T): z = np.linalg.svd(T[1:, 1:]/T[0, 0], compute_uv=False); return 2*math.sqrt(z[0]**2+z[1]**2)
def search(T, seed=1):                                    # alternating search over pairs of analysers, 40 starts
    M = T[1:, 1:]/T[0, 0]; rng = np.random.default_rng(seed); u = lambda v: v/(np.linalg.norm(v)+1e-300); top = 0
    for _ in range(40):
        b, c = u(rng.normal(size=3)), u(rng.normal(size=3))
        for _ in range(200): a, d = u(M@(b+c)), u(M@(b-c)); b, c = u(M.T@(a+d)), u(M.T@(a-d))
        top = max(top, a@M@(b+c)+d@M@(b-c))
    return top
def linear(T, one_side=False):                             # sigma_x, sigma_z only: on both sides, or on the first side only
    M = T[1:, 1:]/T[0, 0]; z = np.linalg.svd(M[[0, 2]] if one_side else M[np.ix_([0, 2], [0, 2])], compute_uv=False); return 2*math.sqrt(z[0]**2+z[1]**2)
q = lambda m: m*m*(1+m)**2+8
def formula(G, chi):                                       # G = (Lambda_0, Lambda_1, Lambda_2)
    m = math.cos(chi); N = 4/3*G[0]+G[2]*(q(m)-8)/6; return 2*G[2]*((m*m+4*m+7)/12)**2/N, 2*G[1]*((1+m)/2)**2/N, N
val = lambda V, W: 2*math.sqrt(V*V+max(V*V, W*W))
F = 1420.405751; WID = 99.76; x, y = F/60/WID, F/24/WID   # splitting of 2p_3/2 and 2p_1/2 by the proton spin, in units of the width
bx, by = x*x/(1+x*x), y*y/(1+y*y); print('proton: splittings %.2f %.2f MHz x=%.4f y=%.4f' % (F/60, F/24, x, y))
nt = 6000; tt = (np.arange(nt)+.5)/nt*30; wt = np.exp(-tt)*30/nt; wt /= wt.sum()
hyp = lambda P, a: [(ww, P@ex(a*(P@IJ@P), t)) for ww, t in zip(wt, tt)]
L3 = (2/3, 5/9, 1/3); L1 = (1/3, 2/9, 0.); H3 = (2/3, 5/9*(1-bx/8), 1/3*(1-3*bx/8)); H1 = (1/3, 2/9*(1-by/2), 0.); add = lambda a, b: tuple(p+r for p, r in zip(a, b))
R3, R1 = channel(hyp(P32, x/2)), channel(hyp(P12, y))      # I.J has the distance j+1/2 between its two values
cases = {'j=3/2': (channel([(1, P32)]), L3), 'both': (channel([(1, P32), (1, P12)]), add(L3, L1)), 'j=1/2': (channel([(1, P12)]), L1), 'nospin': (channel([(1, np.eye(12))]), (1, 1, 1)),
         'proton,j=3/2': (R3, H3), 'proton,both': (R3+R1, add(H3, H1)), 'proton,j=1/2': (R1, H1)}
dev = devs = 0.
for n, (R, G) in cases.items():
    for d in (.01, 20, 32, 45, 70, 90):
        c = math.radians(d); T = corr(R, c); v, w, N = formula(G, c); C = T/T[0, 0]; e = max(abs(C-np.diag([1, v, -w, v])).max(), abs(T[0, 0]-N), abs(best(T)-val(v, w)))
        if 'proton' in n: e = min(e, 1.) ; pdev = max(globals().get('pdev', 0), e)
        else: dev = max(dev, e)
        devs = max(devs, abs(search(T)-val(v, w)))
        if d in (.01, 32): print('case %s angle=%g V=%.6f W=%.6f Smax=%.4f linear=%.4f oneside=%.4f' % (n, d, C[3, 3], -C[2, 2], best(T), linear(T), linear(T, True)))
    f = lambda c: val(*formula(G, c)[:2])-2; lo, hi = 0., 1.57
    if f(1e-6) > 1e-9:
        for _ in range(60): z = (lo+hi)/2; lo, hi = (z, hi) if f(z) > 0 else (lo, z)
        print('limit %s degrees=%.3f' % (n, math.degrees(lo)))
print('largest deviation: matrices against formulas %.1e, with proton spin (sum over delays) %.1e, free search %.1e' % (dev, pdev, devs))
def axis(L0, La1, La2): N = Fr(4, 3)*L0+Fr(2, 3)*La2; V = 2*La2/N; W = 2*La1/N; return V, W, V*V+max(V*V, W*W)
E3, E1 = (Fr(2, 3), Fr(5, 9), Fr(1, 3)), (Fr(1, 3), Fr(2, 9), Fr(0))
for n, G in (('j=3/2', E3), ('both', add(E3, E1)), ('j=1/2', E1), ('nospin', (Fr(1),)*3)): print('exact %s V=%s W=%s Ssq/4=%s' % ((n,)+axis(*G)))
X, Y = Fr(1, 7), Fr(2, 5); BX, BY = X/(1+X), Y/(1+Y)       # rational test of the closed forms with x^2 = 1/7, y^2 = 2/5
g3 = (Fr(2, 3), Fr(5, 9)*(1-BX/8), Fr(1, 3)*(1-3*BX/8)); g1 = (Fr(1, 3), Fr(2, 9)*(1-BY/2), Fr(0)); D = 56+53*X
ok = axis(*g3)[:2] == (3*(8+5*X)/(40+37*X), 5*(8+7*X)/(40+37*X)) and axis(*g1)[:2] == (0, (2+Y)/(2*(1+Y))) and axis(*add(g3, g1))[:2] == (3*(8+5*X)/D, (56+48*Y+51*X+43*X*Y)/((1+Y)*D)); print('closed forms with proton spin (rational numbers)', ok)
for a in (0, .5, 2/3, 1): T = corr(channel([(1, P32*np.exp(-1j*math.pi*a)+P12)]), 1e-4); print('beat phase/pi=%.3f V=%.5f Smax=%.4f linear=%.4f' % (a, T[3, 3]/T[0, 0], best(T), linear(T)))
r2 = math.sqrt(2); ph = math.acos((7/r2-3)/(6-r2)); per = 1e3/10.95; print('linear polarisers: phase=%.4f window_ps=%.2f period_ps=%.1f' % (ph, ph/(2*math.pi)*per, per))
for n, G in (('nospin', (1, 1, 1)), ('j=3/2', L3), ('both', add(L3, L1))):
    eta = lambda c: 3/8*(1-math.cos(c))*formula(G, c)[2]/G[0]; print('partner %s eta32=%.4f settings32=%d eta90=%.4f' % (n, eta(math.radians(32)), int(2/eta(math.radians(32))-1), eta(math.pi/2)))
check(200); print('RESULT a2 done')
