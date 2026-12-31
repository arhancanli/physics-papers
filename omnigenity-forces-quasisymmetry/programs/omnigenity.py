#!/usr/bin/env python3
"""Checks of formulas and numbers in "Exact omnigenity in a smooth plasma equilibrium forces quasisymmetry".
usage: python3 omnigenity.py      needs numpy; one thread; about a minute; stops itself at 280 MB.
Parts A and D use exact rational arithmetic. Parts B, C and E are floating point. This does not verify the proofs."""
import sys, resource, math
from fractions import Fraction as Q
import numpy as np
bad = 0
def peak():
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return r / (1 << 20) if sys.platform == 'darwin' else r / 1024
def test(ok, text, control=False):
    global bad
    if peak() > 280: print('STOPPED: memory'); sys.exit(1)
    print(('ok ' if ok else 'BROKEN ') + text + (' (must fail)' if control else ''), flush=True)
    bad += (not ok)

# ---------- A. The recursion behind Lemma 1, exactly, for a polynomial steady flow (Hill's vortex) ----------
def add(p, q, c=1):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) + c * v
        if r[k] == 0: del r[k]
    return r
def mul(p, q):
    r = {}
    for a, u in p.items():
        for b, v in q.items():
            k = (a[0]+b[0], a[1]+b[1], a[2]+b[2]); r[k] = r.get(k, 0) + u*v
    return {k: v for k, v in r.items() if v}
def dif(p, i):
    r = {}
    for k, v in p.items():
        if k[i]:
            m = list(k); m[i] -= 1; r[tuple(m)] = v*k[i]
    return r
X2, Y2, Z2 = (2,0,0), (0,2,0), (0,0,2)
hill = [{(1,0,1): Q(2)}, {(0,1,1): Q(2)}, {(0,0,0): Q(2), X2: Q(-4), Y2: Q(-4), Z2: Q(-2)}]
def recursion(u, N=5):
    """orders up to which the divergence identity and the curl identity of the coefficients v_n hold"""
    v = [None, u]
    for n in range(2, N+1):
        w = []
        for i in range(3):
            s = {}
            for j in range(3): s = add(s, mul(u[j], dif(v[n-1][i], j)))
            w.append({k: c/n for k, c in s.items()})
        v.append(w)
    g = [None] + [[[dif(v[n][i], j) for j in range(3)] for i in range(3)] for n in range(1, N+1)]
    odiv = ocur = N; two = [(0,1),(0,2),(1,2)]
    for n in range(N, 0, -1):
        s = {}
        for i in range(3): s = add(s, g[n][i][i])
        for j in range(1, n):
            for a, b in two:
                s = add(s, mul(g[j][a][a], g[n-j][b][b])); s = add(s, mul(g[j][a][b], g[n-j][b][a]), -1)
        for j in range(1, n):
            for k in range(1, n-j):
                l = n-j-k
                for p, sg in (((0,1,2),1),((1,2,0),1),((2,0,1),1),((0,2,1),-1),((2,1,0),-1),((1,0,2),-1)):
                    s = add(s, mul(mul(g[j][0][p[0]], g[k][1][p[1]]), g[l][2][p[2]]), sg)
        if s: odiv = n-1
        if n > 1:
            for a, b in two:
                s = add({}, add(g[n][b][a], g[n][a][b], -1), n)
                for j in range(1, n):
                    for i in range(3):
                        s = add(s, mul(g[j][i][a], g[n-j][i][b]), j); s = add(s, mul(g[j][i][b], g[n-j][i][a]), -j)
                if s: ocur = n-1
    return odiv, ocur
a = recursion(hill)
test(a == (5, 5), "A1 Hill's vortex: divergence and curl identities of the coefficients v_n hold exactly up to order %d and %d" % a)
b = recursion([add(hill[0], {Y2: Q(1)}), hill[1], hill[2]])
test(b[0] == 5 and b[1] < 5, 'A2 a divergence-free field that is not an equilibrium: the curl identity breaks at order %d' % (b[1]+1), True)
c = recursion([add(hill[0], {X2: Q(1)}), hill[1], hill[2]])
test(c[0] < 5, 'A3 a field with divergence: the divergence identity breaks at order %d' % (c[0]+1), True)

# ---------- B. The drift formula: direct integration of the guiding-centre drift against dK/dY ----------
GX, GW = np.polynomial.legendre.leggauss(80)
def root(f, lo, hi):
    a, b = f(lo), f(hi)
    assert a*b < 0
    for _ in range(60):
        m = .5*(lo+hi)
        if f(m)*a > 0: lo = m
        else: hi = m
    return .5*(lo+hi)
def quad(h, xl, xr):
    """integral over a well, bounce points smoothed by X = centre + half width * sin t"""
    c, r = .5*(xl+xr), .5*(xr-xl); t = GX*math.pi/2
    return float(np.sum(GW*math.pi/2*r*np.cos(t)*h(c+r*np.sin(t))))
def F(X, Y): return 1 + .2*np.cos(X) + .03*np.cos(1.3*X+Y+.4) + .02*np.sin(2.1*X-1.7*Y)
def FY(X, Y): return -.03*np.sin(1.3*X+Y+.4) - .034*np.cos(2.1*X-1.7*Y)
def ends(b, Y): return root(lambda x: F(x, Y)-b, 0, math.pi), root(lambda x: F(x, Y)-b, math.pi, 2*math.pi)
def K(b, Y): return quad(lambda x: np.sqrt(np.maximum(0, 1-F(x, Y)/b))/F(x, Y), *ends(b, Y))
def drift(b, Y, curv=1.):      # m = q = v = 1; two passes; dt = dX/(F v_par); v_d.grad s = F_Y (v_par^2 + v_perp^2/2)/F
    def h(x):
        f = F(x, Y); p = 1-f/b
        return 2*FY(x, Y)*(curv*p + f/(2*b))/(f*f*np.sqrt(p))
    return quad(h, *ends(b, Y))
r1 = r2 = 0
for bb in (.95, 1.02, 1.1):
    for Y in (.3, 1.9, 4.):
        k = -2*(K(bb, Y+1e-4)-K(bb, Y-1e-4))/2e-4
        r1 = max(r1, abs(drift(bb, Y)-k)); r2 = max(r2, abs(drift(bb, Y, 0.)-k))
test(r1 < 1e-7, 'B1 net radial drift per bounce = -(2mv/q) dK/dY, nine wells, largest difference %.1e' % r1)
test(r2 > 1e-3, 'B2 without the curvature drift the formula is wrong by up to %.1e' % r2, True)

# ---------- C. Fields on one torus: phi and theta are straight-field-line angles, theta = alpha + iota phi ----------
def spread(f, iota, lo, mid, hi, bs, n=24):
    """relative spread over the field lines alpha of K(b, alpha), largest over the levels b; X = phi along a line"""
    out = 0
    for b in bs:
        ks = []
        for al in np.arange(n)*2*math.pi/n:
            g = lambda p: f(al+iota*p, p)
            l, m, h = lo(al), mid(al), hi(al)
            xl, xr = root(lambda p: g(p)-b, l, m), root(lambda p: g(p)-b, m, h)
            ks.append(quad(lambda p: np.sqrt(np.maximum(0, 1-g(p)/b))/g(p), xl, xr))
        out = max(out, (max(ks)-min(ks))/np.mean(ks))
    return out
gold = (math.sqrt(5)-1)/2; bs = (.85, .95, 1.05, 1.15)
for name, M, N in (('toroidally', 1, 0), ('helically', 1, 1), ('poloidally', 0, 1)):
    k = M*gold-N; s = math.copysign(1, k)       # chi = M alpha + k phi
    at = lambda al, c: (s*c-M*al)/k
    w = spread(lambda t, p: 1+.2*np.cos(M*t-N*p), gold, lambda al: at(al, 0), lambda al: at(al, math.pi), lambda al: at(al, 2*math.pi), bs)
    test(w < 1e-12, 'C quasisymmetric, contours closed %s: spread of K over the lines %.1e' % (name, w))
w = spread(lambda t, p: 1+.2*np.cos(p-.3*np.cos(2*t-p)), .5, lambda al: .3*math.cos(2*al), lambda al: math.pi+.3*math.cos(2*al), lambda al: 2*math.pi+.3*math.cos(2*al), bs)
test(w < 1e-12, 'C4 closed lines (iota = 1/2), analytic, contours not straight: spread of K %.1e' % w)
def flat(iota, sig=.4):
    """levels b = 1 - .2 cos x are taken at phi = pi +- x + q(x) s(line), q flat at the minimum x = 0 and the maximum x = pi"""
    def q(x):
        x = np.clip(x, 2e-3, math.pi-2e-3); return np.exp(1.2-1/x-1/(math.pi-x))
    def f(t, p):
        s = sig*np.cos(t-iota*(p-math.pi)); d = np.asarray(p-math.pi, float); e = np.where(d > 0, 1., -1.); d = abs(d)
        lo, hi = np.zeros_like(d), np.full_like(d, math.pi)
        for _ in range(55):
            m = .5*(lo+hi); up = m+e*q(m)*s < d; lo, hi = np.where(up, m, lo), np.where(up, hi, m)
        return 1-.2*np.cos(.5*(lo+hi))
    return f, sig*float(np.max(q(np.linspace(.01, 3.13, 400))))
f, amp = flat(gold)
GX, GW = np.polynomial.legendre.leggauss(500)
w = spread(f, gold, lambda al: 0., lambda al: math.pi, lambda al: 2*math.pi, (.9, 1.05), 8)
GX, GW = np.polynomial.legendre.leggauss(80)
test(w < 1e-9 and amp > .05, 'C5 irrational lines, smooth but not analytic at the maximum: spread of K %.1e, contours bent by up to %.2f rad' % (w, amp))
w = spread(lambda t, p: 1+.2*np.cos(p)+.02*np.cos(t), gold, lambda al: -.1, lambda al: math.pi, lambda al: 2*math.pi+.1, (.95, 1.05))
test(w > 1e-3, 'C6 irrational lines, analytic, not quasisymmetric: spread of K %.1e, so not omnigenous' % w, True)

# ---------- D. The smallest error in the linear model, certified in exact rational arithmetic ----------
def pi_iv():
    def at(n, T=60):
        s = Q(0)
        for k in range(T): s += Q((-1)**k, (2*k+1)*n**(2*k+1))
        return s, Q(1, (2*T+1)*n**(2*T+1))
    a, ea = at(5); b, eb = at(239); e = 16*ea+4*eb
    return 16*a-4*b-e, 16*a-4*b+e
PL, PH = pi_iv()
def sin_iv(x, T=30):
    s = Q(0); t = x
    for k in range(T): s += t; t = -t*x*x/((2*k+2)*(2*k+3))
    return s-abs(t), s+abs(t)
def cut(x, up):                 # outward rounding to 200 binary digits
    n = x*(1 << 200); m = n.numerator//n.denominator
    return Q(m+(1 if up else 0), 1 << 200)
def matrix(mu, N):
    """A = (1/2)(delta + s/(n+k+2mu)), s = sin(2 pi mu)/pi, with a bound for the error of all eigenvalues"""
    m = min(mu, Q(1, 2)-mu)     # sin(2 pi mu) = sin(2 pi (1/2-mu)); 2 pi m <= pi/2, where the sine increases
    lo, hi = cut(sin_iv(cut(2*m*PL, False))[0]/PH, False), cut(sin_iv(cut(2*m*PH, True))[1]/PL, True)
    R = range(-N, N+1); s = (lo+hi)/2
    A = [[(Q(int(n == k))+s/(n+k+2*mu))/2 for k in R] for n in R]
    return A, (hi-lo)/2*(2*N+1)*max(abs(1/(n+k+2*mu)) for n in R for k in R)
def below(A, x):
    """number of eigenvalues of A below x: negative pivots of A - x"""
    n = len(A); B = [[A[i][j]-(x if i == j else 0) for j in range(n)] for i in range(n)]; c = 0
    for i in range(n):
        p = B[i][i]
        if p == 0: return None
        c += p < 0
        for j in range(i+1, n):
            f = B[j][i]/p
            if f:
                for k in range(j, n): B[j][k] -= f*B[i][k]
                for k in range(j, n): B[k][j] = B[j][k]
    return c
def smallest(mu, N, steps=24):
    A, err = matrix(mu, N); e = 0
    while below(A, Q(1, 4**(e+1))) > 0: e += 1       # bracket within a factor of four
    lo, hi = Q(1, 4**(e+1)), Q(1, 4**e)
    for _ in range(steps):
        m = (lo+hi)/2
        if below(A, m) > 0: hi = m
        else: lo = m
    return lo-err, hi+err, A, err
lam = {}
for mu in (Q(5, 100), Q(18, 100), Q(37, 100)):
    row = []
    for N in range(1, 7):
        lo, hi, A, err = smallest(mu, N); lam[mu, N] = (lo, hi)
        assert below(A, lo+err) == 0 and below(A, hi-err) >= 1 and 0 < lo < hi < lo*Q(1000001, 1000000)
        row.append(math.sqrt(hi))
    test(True, 'D mu = %.2f, smallest error for N = 1..6: ' % mu + ' '.join('%.3e' % x for x in row))
    print('   factor per harmonic: ' + ' '.join('%.1f' % (row[i]/row[i+1]) for i in range(5)))
A, err = matrix(Q(18, 100), 3); x = lam[Q(18, 100), 3][1]*Q(101, 100)
test(below(A, x) != 0, 'D4 a lower bound one per cent too large is refused by the pivots', True)

# ---------- E. The same error measured on wells of the full function |B| = 1 + a cos phi + g, small g ----------
def error(H, mu, a=.2, eps=3e-9):
    n = np.arange(len(H))-(len(H)//2); x0, wt = np.polynomial.legendre.leggauss(32); x0 = (x0+1)*math.pi/2; wt = wt/2
    tot = 0; eps = eps/math.sqrt(.5*np.sum(H*H))
    for x, w in zip(x0, wt):
        for ph in np.arange(8)*math.pi/8:
            wid = []
            for sg in (1, -1):
                g = lambda d, side: sg*eps*np.sum(H*np.cos(ph+(mu-n)*(side*x+d)))
                e = []
                for side in (1, -1):          # shift d of the end at side*x: a(cos x - cos(side x + d)) + g = 0
                    d = 0.; z = a*math.sin(side*x)
                    for _ in range(6): d = -(g(d, side)+2*a*math.sin(side*x+d/2)*math.sin(d/2)-z*d)/z
                    e.append(d)
                wid.append(e[0]-e[1])
            tot += w*((wid[0]-wid[1])/2*a*math.sin(x)/2)**2/8
    return math.sqrt(tot)/(eps*math.sqrt(.5*np.sum(H*H)))
mu = .18; out = []
for N in (1, 2, 3):
    n = np.arange(-N, N+1); S = n[:, None]+n[None, :]
    M = .5*(np.eye(2*N+1)-(-1.)**S*math.sin(2*math.pi*mu)/(math.pi*(S-2*mu)))
    v = np.linalg.eigh(M)[1][:, 0]; out.append((error(v, mu), math.sqrt(lam[Q(18, 100), N][0])))
test(all(abs(p/q-1) < .02 for p, q in out), 'E1 widths of wells, mu = 0.18, N = 1, 2, 3: ' + ', '.join('%.3e (linear %.3e)' % z for z in out))
e = error(np.array([0., 1., 0.]), mu)
test(e > .5, 'E2 one harmonic alone, not optimised: error %.2f' % e, True)
print('peak memory %.0f MB' % peak()); print('RESULT ALL PASSED' if not bad else 'RESULT FAILED')
