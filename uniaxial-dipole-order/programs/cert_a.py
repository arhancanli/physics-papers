# Program A.  Certified values of e_0 and T_0 for uniaxial dipoles; numbering as in the paper.
# Ball arithmetic (python-flint, Arb) for all special functions; sums over many terms in double precision
# with an explicit bound for the rounding error (constant EPS below).
# Representation: Bessel series along the columns, short-range remainder in real space (Section 7 of the paper).
# usage: python -I -B cert_a.py [e0 | t0 | control | all]
import sys, math, resource
import numpy as np
from flint import arb, ctx, fmpq
ctx.prec = 160
PI = arb.pi(); GAM = arb.const_euler()
EPS = 1e-11                       # relative allowance for double precision sums (at most 3000 operations, each 1.2e-16)
def up(x): return math.nextafter(float(arb(x).upper()), math.inf)
def lo(x): return math.nextafter(float(arb(x).lower()), -math.inf)
def ball(a, b): return arb(a).union(arb(b))
def mem():
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)
    if r > 1000: print('STOP memory', r); sys.exit(3)
    return r

class Lattice:
    """columns: displacement (v1,v2) in the basis a1,a2 of one layer (sixths), kind 0/1, graph distance n"""
    def __init__(s, typ, R):
        s.typ = typ
        if typ == 'bct': s.gram = (1, 0, 1); s.tau = (3, 3); s.deg = 4; s.l2 = fmpq(1, 2); s.L = arb(1)/arb(2).sqrt(); s.th = PI/2; s.w2 = fmpq(1, 4); s.dens = 2; s.cov2 = fmpq(1, 4); s.area = arb(1)
        if typ == 'hex': s.gram = (1, fmpq(-1, 2), 1); s.tau = (2, 4); s.deg = 3; s.l2 = fmpq(1, 3); s.L = arb(1); s.th = 2*PI/3; s.w2 = fmpq(1, 3); s.dens = 4/arb(3).sqrt(); s.cov2 = fmpq(1, 3); s.area = arb(3).sqrt()/2
        if typ == 'st':  s.gram = (1, 0, 1); s.tau = None; s.deg = 4; s.l2 = fmpq(1); s.L = arb(1); s.th = PI/2; s.w2 = fmpq(1, 2); s.dens = 1; s.cov2 = fmpq(1, 2); s.area = arb(1)
        s.l = arb(s.l2).sqrt(); s.wr = arb(s.w2).sqrt(); s.cov = arb(s.cov2).sqrt(); s.R = R
        # all columns up to distance R*l, graph distance by breadth first search on nearest-neighbour steps
        r2 = lambda x, y: (fmpq(x*x)*s.gram[0] + 2*fmpq(x*y)*s.gram[1] + fmpq(y*y)*s.gram[2])/36
        m = int(math.ceil(1.3*float(s.l)*R)) + 3
        pts = {}
        for i in range(-m, m+1):
            for j in range(-m, m+1):
                pts[(6*i, 6*j)] = 0
                if s.tau: pts[(6*i+s.tau[0], 6*j+s.tau[1])] = 1
        near = [d for d in {(a[0]-b[0], a[1]-b[1]) for a in [(0, 0)]+([s.tau] if s.tau else []) for b in pts if abs(b[0]) < 13 and abs(b[1]) < 13} if d != (0, 0) and r2(*d) == s.l2]
        dist = {(0, 0): 0}; fr = [(0, 0)]
        while fr:
            nx = []
            for p in fr:
                for d in near:
                    q = (p[0]+d[0], p[1]+d[1])
                    if q in pts and q not in dist: dist[q] = dist[p]+1; nx.append(q)
            fr = nx
        lim = fmpq(R*R)*s.l2
        s.v = sorted((r2(*p), pts[p], p, dist[p]) for p in pts if p != (0, 0) and p in dist and r2(*p) <= lim)
        s.shells = sorted({(a, k) for a, k, p, n in s.v})
        assert sum(1 for x in s.v if x[3] == 1) == s.deg
    def eps(s, k): return -1 if k else 1
    def count(s, j):        # upper bound for the number of columns at distance in [j l,(j+1) l)
        a = arb(j+1)*s.l + s.cov; b = arb(j)*s.l - s.cov
        return s.dens*PI*(a*a - (b*b if j > 1 else 0))

def Bk(n, x):       # K_n decreases, so a ball is mapped through its end points
    a, z = arb(x.lower()), arb(x.upper()); return arb(a).bessel_k(n).union(arb(z).bessel_k(n))
def K0(x): return Bk(0, x)
def Jbar(lat, r2, kind, c, M=9):       # static coupling of two columns (2.3)
    r = arb(r2).sqrt(); x = 2*PI*r/c; t = arb(0); e = lat.eps(kind)
    for m in range(1, M+1): t += e**m*(2*PI*m/c)**2*K0(m*x)
    q = (-x).exp(); rem = (2*PI/c)**2*K0(x)*(M+1)**2*q**M/(1-(arb(M+2)/(M+1))**2*q)
    return -(4/c)*(t + arb(0, up(rem)))
def e0(lat, c, M=9):
    J = {k: Jbar(lat, k[0], k[1], c, M) for k in lat.shells}
    s = arb(0); nn = None
    for r2, k, p, n in lat.v:
        if n == 1: nn = J[(r2, k)]
        else: s += fmpq(n, lat.deg)*J[(r2, k)].__abs__()
    # columns farther than R l: graph distance n <= 2 r/l, |Jbar| <= (4/c) k1^2 K0(k1 r) * 2, K0(y) <= sqrt(pi/2y) e^-y
    tail = arb(0)
    for j in range(lat.R, lat.R+40):
        y = 2*PI*j*lat.l/c; tail += lat.count(j)*arb(2*(j+1))/lat.deg*(8/c)*(2*PI/c)**2*(PI/(2*y)).sqrt()*(-y).exp()
    return nn - s - arb(0, up(2*tail)), J, nn

def run_e0():
    ok = True
    print('# e_0 at the crystals of the paper (unit p^2/a^3), certified lower and upper bound')
    for name, typ, c in CRYST:
        lat = Lattice(typ, 9); v = e0(lat, c)[0]; print('e0 %-26s in [%.8f, %.8f]' % (name, lo(v), up(v))); ok &= lo(v) > 0
    print('# e_0 > 0 on whole ranges of c/a')
    for typ, cs, c1 in (('bct', fmpq(6, 5), fmpq(8, 5)), ('hex', fmpq(9, 10), fmpq(142, 100))):
        lat = Lattice(typ, 9)
        # 0 < c/a <= cs: with x = 2 pi l/c, K0(r x) <= K0(x) e^{-(r-1)x}:  e_0/(4 k1^2 K0(x)/c) >= 1 - 4 e^{-x} - sum (n/deg) sum_m m^2 e^{-x(m r-1)}; right side increases with x
        x = 2*PI*lat.l/arb(cs); s = 1 - 4*(-x).exp()
        for r2, k, p, n in lat.v:
            if n > 1:
                r = (arb(r2)/arb(lat.l2)).sqrt(); s -= arb(n)/lat.deg*sum((arb(m*m)*(-x*(m*r-1)).exp() for m in range(1, 9)), arb(0))*(1+arb(0, 1e-9))
        for j in range(9, 60): s -= lat.count(j)*arb(2*(j+1))/lat.deg*2*(-x*(j-1)).exp()
        s -= arb(0, 1e-12)
        good = lo(s) > 0 and lo(x) > 1.4; ok &= good
        print('range %s 0 < c/a <= %s : normalised lower bound %.4f  %s' % (typ, cs, lo(s), good))
        a = cs; n = 0; worst = 9.; h = fmpq(1, 100)
        while a < c1:
            b = min(a+h, c1); v = lo(e0(lat, ball(arb(a), arb(b)), 6)[0])
            if v > 0: a = b; n += 1; worst = min(worst, v); h = min(2*h, fmpq(1, 50))
            else:
                h = h/2
                if h < fmpq(1, 10**6): ok = False; print('range', typ, 'FAILED at', a); break
        print('range %s %s <= c/a <= %s : %d intervals, smallest lower bound %.6f  %s' % (typ, cs, c1, n, worst, a == c1))
    return ok

def Fb(y): return (2+arb(9)/2*y+y*y)*(PI/(2*y)).sqrt()*(-y).exp()     # |d^2/dk^2 k^2 K0(k r)| <= Fb(k r) for k r >= 1; decreasing
def d4(y): return (7+y*y)*K0(y) + (2/y-6*y)*Bk(1, y)            # fourth derivative of y^2 K0(y)

class Symbols:
    """tables on an N x N grid of the cell of the reciprocal lattice; q -> -q gives the complex conjugate matrix,
    so half of the cell suffices; for the square layers the mirror q1 -> -q1 leaves a quarter"""
    def __init__(s, lat, c, N, nK=4):
        s.lat = lat; s.c = c; s.N = N; s.H = N//2
        i, j = np.meshgrid(np.arange((N if lat.typ == 'hex' else N//2)+1), np.arange(s.H+1), indexing='ij'); s.shape = i.shape
        P = 6*N; ang = [2*PI*k/P for k in range(P)]
        cs = np.array([float(a.cos().mid()) for a in ang]); sn = np.array([float(a.sin().mid()) for a in ang])     # error < 2e-16
        ns = len(lat.shells); ix_ = {k: n for n, k in enumerate(lat.shells)}          # columns of one shell have the same coefficient: tables per shell
        s.cos = np.zeros((ns,)+s.shape); s.sin = np.zeros((ns,)+s.shape); s.v2 = np.zeros(ns); s.num = np.zeros(ns)
        for r2, k, p, d in lat.v:
            n = ix_[(r2, k)]; ix = (i*p[0]+j*p[1]) % P; s.cos[n] += cs[ix]; s.v2[n] += (p[0]**2+p[1]**2)/36.; s.num[n] += 1
            if k: s.sin[n] += sn[ix]
        s.kind = np.array([k for r2, k in lat.shells])
        # reciprocal vectors: q = (s b1 + t b2)/N; |s b1+t b2|^2 = (2 pi)^2 (inverse Gram form)
        g = [float(x) for x in lat.gram]; det = g[0]*g[2]-g[1]**2
        qf = lambda x, y: (g[2]*x*x - 2*g[1]*x*y + g[0]*y*y)/det
        s.K = []; s.phase = []
        for a in range(-nK, nK+1):
            for b in range(-nK, nK+1):
                Q = 2*math.pi*np.sqrt(qf(i/N+a, j/N+b)); Q = np.maximum(np.maximum(Q[:-1, :-1], Q[1:, :-1]), np.maximum(Q[:-1, 1:], Q[1:, 1:]))*(1+1e-13)  # largest |q+K| on each small cell
                sh = np.empty(Q.shape); s2 = np.empty(Q.shape)
                for ix in np.ndindex(Q.shape):
                    u = arb(float(Q[ix]))*c/2; sh[ix] = up(u.sinh()); s2[ix] = up((u/2).sinh()**2) if lat.tau else 0.
                s.K.append((Q, sh, s2)); s.phase.append(((a*lat.tau[0]+b*lat.tau[1]) % 6) if lat.tau else 0)
        s.A2 = lo(2*PI/lat.area)
        s.ph = [complex(math.cos(math.pi*k/3), -math.sin(math.pi*k/3)) for k in range(6)]
    def Blow(s, k2):            # lower bound of B(kappa,q)/kappa^2 on every small cell, for all kappa <= k2 (Lemma 3.4: decreasing in Q and kappa)
        psi = k2*s.c/2; b = np.zeros(s.K[0][0].shape); g = np.zeros(s.K[0][0].shape, complex)
        if s.lat.tau:
            sp = (psi/2).sin()**2; sm = (psi/2).cos()**2; pre = lo(sp*sm/(k2*k2)); spu, smu = up(sp), up(sm)
            for (Q, sh, s2), m in zip(s.K, s.phase):
                f = s.A2*2*Q/sh*pre; lp = f/(s2+spu); lm = f/(s2+smu)
                b += (lp+lm)/2; g += (lp-lm)/2*s.ph[m]
        else:                   # simple tetragonal: 2 pi Q coth(u) s/(sinh^2 u+s), s = sin^2(kappa c/2)
            ss = psi.sin()**2; pre = lo(ss/(k2*k2)); su = up(ss)
            for Q, sh, s2 in s.K: b += s.A2*Q*np.sqrt(1+1/sh**2)*pre/(sh**2+su)
        return b*(1-EPS), g     # the error of g is covered by EPS*b (|g| <= b)
    def check(s, b, g, w, curv, d0, extra):
        """smallest rho >= 0 such that rho*Blow + Rem >= 0 on every cell: tested at the four corners and at both ends w[0], w[1] of the
        kappa interval; between them the error of linear interpolation is subtracted"""
        A = s.kind == 0; tabs = []; top = np.zeros(len(curv)); dm = float(d0.mid()); cv = np.array(curv)
        for ww in w:
            m = np.array([float(x.mid()) for x in ww]); ev = np.array([up(abs(x-arb(float(y)))) for x, y in zip(ww, m)]); top = np.maximum(top, abs(m)+ev)
            d = np.tensordot(m[A], s.cos[A], 1) + dm; o = np.tensordot(m[~A], s.cos[~A], 1) + 1j*np.tensordot(m[~A], s.sin[~A], 1) if (~A).any() else 0*d
            tabs.append((d, o, float((ev*s.num).sum())))
        top = top+cv; err = float((cv*s.num).sum())*(1+1e-9) + max(x[2] for x in tabs)*(1+1e-9) + up(abs(d0-arb(dm))) + extra + EPS*(float((top*s.num).sum())+abs(dm)) + 4*math.pi**2/(8*s.N**2)*float((top*s.v2).sum())*(1+1e-9)
        cor = [(slice(None, -1), slice(None, -1)), (slice(1, None), slice(None, -1)), (slice(None, -1), slice(1, None)), (slice(1, None), slice(1, None))]
        assert np.isfinite(b).all() and np.isfinite(g).all() and all(np.isfinite(x[0]).all() and np.isfinite(x[1]).all() for x in tabs) and math.isfinite(err)
        def margin(rho): return min(float((rho*b + d[x] - abs(rho*g+o[x]) - err - 2*EPS*rho*b).min()) for x in cor for d, o, _ in tabs)
        if margin(0.) > 0: return 0., margin(0.)
        a, z = 0., 64.
        assert margin(z) > 0
        while z-a > 2e-4: y = (a+z)/2; a, z = (a, y) if margin(y) > 0 else (y, z)
        return z, margin(z)

STEP = 0.05
def table4():        # D4[i] >= |d4| on [i STEP,(i+1) STEP], for arguments between 0.5 and 46
    t = np.zeros(925)
    for i in range(9, 925): t[i] = up(abs(d4(ball(arb(i)/20, arb(i+1)/20))))
    return t
D4 = None
def remainder(lat, c, k1, k2):
    """R_kappa(v)/kappa^2 at kappa = k1 and at kappa = k2, and a bound for (k2-k1)^2/8 times its second derivative on [k1,k2]:
    R/kappa^2 = (2/c) sum eps^m int (1-|t|) f''(k_m+kappa t) dt, so |second derivative| <= (2/c) sum_m sup |f|/6, f = r^2 d4(y)"""
    global D4
    if D4 is None: D4 = table4()
    f = lambda k, r: k*k*K0(k*r); ends = ({}, {}); curv = {}
    for r2, kind in lat.shells:
        r = arb(r2).sqrt(); t = [arb(0), arb(0)]; cv = 0.; e = lat.eps(kind); rest = arb(0)
        for m in range(1, 7):
            q = 2*PI*m/c; ya, yb = lo((q-k2)*r), up((q+k2)*r)
            if ya > 40 or m == 6: rest = arb(0, up(4*Fb((q-k2)*r))); break       # this and all larger m (Fb >= 1 also bounds the interpolation there)
            for n, k in enumerate((k1, k2)):
                y = q*r; t[n] += e**m*((2+y*y)*K0(y)-3*y*Bk(1, y) if k == 0 else (f(q+k, r)+f(q-k, r)-2*f(q, r))/(k*k))
            cv += float(D4[int(ya/STEP*(1-1e-12)):int(yb/STEP*(1+1e-12))+1].max()) if yb < 46 else float(D4[int(ya/STEP*(1-1e-12)):].max()) + up(50*Fb(arb(46)))
        for n in (0, 1): ends[n][(r2, kind)] = 2/c*(t[n]+rest)
        curv[(r2, kind)] = up((k2-k1)**2/8/6*(2/c)*r*r*cv + 2/c*abs(rest))
    far = arb(0); farn = arb(0)
    for j in range(lat.R, lat.R+60):
        s = sum((Fb((2*PI*m/c-k2)*j*lat.l) for m in range(1, 6)), arb(0)); far += lat.count(j)*(4/c)*s; farn += lat.count(j)*(4/c)*s*arb(2*(j+1))/lat.deg
    return ends, curv, far*2, farn*2

def onsite(c, r0, k1, k2):           # enclosure of the diagonal term D(kappa)/kappa^2, logarithms cancelled by hand (7.1)
    x = ball(k1, k2)*c; y = ball(k1, k2)*r0; P = arb(0)
    for k in range(1, 12): P += abs(arb(fmpq.bernoulli(2*k)))*x**(2*k)/(2*k*arb(2*k+2).gamma()*(2*k+2))
    P += arb(0, 1e-9)                # terms k >= 12: below 2 (x/2pi)^{2k}/(2k)^3 <= 2^{-23}/1700 each, ratio 1/4
    S = arb(0); h = arb(0); q = y*y/4; t = arb(1)
    for k in range(1, 25): h += arb(1)/k; t = t*q/(k*k); S += h*t
    S += arb(0, 1e-12)
    return 3/c + 2/c*((r0/(2*c)).log()+GAM) + 4/c*P - 2/c*S/y.bessel_i(0)

def Xbar(lat, k, w, n=200):         # upper bound of (1/2pi) / int_0^w dt/[(L+theta t) K0(kappa t)], lower Riemann sums
    s = arb(0)
    for j in range(1, n):
        a = w*j/n; b = w*(j+1)/n; s += ((lat.L+lat.th*b)/(lat.L+lat.th*a)).log()/lat.th/K0(k*a)
    return 1/(2*PI*s)

def T0(name, typ, c, r0f, x0, Jx=0, N=192, verbose=True):
    if typ == 'hex': N = 48
    lat = Lattice(typ, 13); ee, J, nn = e0(lat, c); ee = ee + Jx; r0 = lat.l*arb(r0f); w = lat.wr - r0
    kmax = PI/c; g = [fmpq(1, 200), fmpq(1, 60), fmpq(1, 30), fmpq(1, 20)] + [fmpq(i, 80) for i in range(5, 81)]
    sym = Symbols(lat, c, N, 5 if typ == 'hex' else 3); rows = []; a = arb(0)
    for i, z in enumerate(g):
        b = kmax*arb(z); ends, curv, far, farn = remainder(lat, c, a, b)
        cq = (c*c/8 if i == 0 else 2*(a*c/4).sin()**2/(a*a), 2*(b*c/4).sin()**2/(b*b))      # (1-cos(kappa c/2))/kappa^2 at both ends; second derivative <= c^4/192
        wv = [[ends[n][(r2, k)] - (cq[n]*J[(r2, k)] if k else 0) for r2, k in lat.shells] for n in (0, 1)]
        cu = [curv[(r2, k)] + (up((b-a)**2/8*c**4/192*abs(J[(r2, k)])) if k else 0.) for r2, k in lat.shells]
        farJ = sum((lat.count(j)*(16/c)*(2*PI/c)**2*(-2*PI*j*lat.l/c).exp() for j in range(lat.R, lat.R+40)), arb(0))*c*c/8 if lat.tau else arb(0)
        B, G = sym.Blow(b); rho, mar = sym.check(B, G, wv, cu, onsite(c, r0, a, b), up(far+farJ))
        inv = B/((B-abs(G))*(B+abs(G))*(1-1e-9)) if lat.tau else 1/B
        beta = float(inv.mean())*(1+1e-9)          # kappa^2 beta_kappa
        sup = {x: max(up(abs(ends[0][x])), up(abs(ends[1][x])))+curv[x] for x in lat.shells}
        tail = up(2*beta*(sum((arb(n)/lat.deg*arb(sup[(r2, k)]) for r2, k, p, n in lat.v if n >= 3), arb(0)) + farn))
        kx = b if i == 0 else a                    # Xbar decreases with kappa
        rows.append((a, b, 1+rho, up(Xbar(lat, kx, w)), tail)); a = b; mem()
    # decreasing majorant and its integral
    maj = 0.; tot = arb(0)
    for i in range(len(rows)-1, 0, -1):
        k1, k2, rt, X, t = rows[i]; maj = max(maj, rt*X*(1+1e-12)+t); tot += (k2-k1)*arb(maj)
    k1, k2, rt, X, t = rows[0]; h0 = max(maj, rt*X*(1+1e-12)+t); tot += k2*(arb(h0) + arb(rt)*arb(X)/K0(k2*w))   # logarithm on (0,kappa_1): Section 7.3
    lam = tot*c/(2*PI)*(1 if typ != 'st' else 2); T = (ee if typ != 'st' else 2*ee)/(arb(x0)+lam)
    print('T0 %-26s >= %.5f   e0 >= %.6f  Lambda <= %.4f  (r0/l %s, grid %d, largest rt %.3f)' % (name, lo(T), lo(ee), up(lam), r0f, N, max(r[2] for r in rows)))
    if verbose: print('   kappa c/pi, rt, Xbar, tail: ' + '; '.join('%.3f %.3f %.3f %.3f' % (up(r[1]*c/PI), r[2], r[3], r[4]) for r in rows[::13]))
    sys.stdout.flush(); return lo(T)

def polygons():       # the two sums over closed polygons around a point (Section 6)
    y = 9*(-2*arb('1.3541')).exp(); s = (y/(1-y))**2/9; z = 5*(-arb('1.963')).exp(); t = (z/(1-z)**2 - z - 2*z*z)/25
    print('polygon sums: square %.5f, triangular %.5f (allowed 1/4)' % (up(s), up(t))); return up(s) <= .25 and up(t) <= .25

CRYST = [('bct c/a=0.8', 'bct', arb(fmpq(4, 5))), ('bcc', 'bct', arb(1)), ('bct c/a=1.2', 'bct', arb(fmpq(6, 5))), ('fcc', 'bct', arb(2).sqrt()),
         ('Dy ethyl sulphate 7.04/13.91', 'hex', arb(fmpq(704, 1391))), ('honeycomb c/a=0.5714', 'hex', arb(fmpq(5714, 10000)))]
RUNS = [(fmpq(3, 10), '1.3541', .26), (fmpq(7, 20), '1.3541', .32), (fmpq(2, 5), '1.3541', .24), (fmpq(2, 5), '1.3541', .09), (fmpq(1, 2), '1.963', .17), (fmpq(1, 2), '1.963', .27)]
def run_t0():
    ok = polygons()
    for (name, typ, c), (r0, x0, claim) in zip(CRYST, RUNS):
        T = T0(name, typ, c, r0, x0); good = T >= claim; ok &= good; print('   claimed %.2f: %s' % (claim, good))
    T = T0('simple cubic, Jx=1', 'st', arb(1), fmpq(3, 10), '1.3541', 1); ok &= T >= .73; print('   claimed 0.73: %s' % (T >= .73))
    return ok
def run_control():    # upper bounds of e_0: here e_0 must be negative
    a = up(e0(Lattice('bct', 9), arb(fmpq(17, 10)))[0]); b = up(e0(Lattice('hex', 9), arb(fmpq(3, 2)))[0]); c = up(e0(Lattice('bct', 9), arb(fmpq(1075, 5175))*10)[0])
    print('control bct c/a=1.70: upper bound %.4f; honeycomb c/a=1.50: %.4f; bct c/a=2.077: %.4f' % (a, b, c))
    s = Lattice('bct', 9); s.eps = lambda k: 1; d = up(e0(s, arb(1))[0]); print('control wrong heights of the second kind of columns (bcc): %.4f' % d)
    return max(a, b, c, d) < 0
if __name__ == '__main__':
    what = sys.argv[1] if len(sys.argv) > 1 else 'all'; ok = True
    if what in ('e0', 'all'): ok &= run_e0()
    if what in ('t0', 'all'): ok &= run_t0()
    if what in ('control', 'all'): r = run_control(); print('control rejected:', r); ok &= r
    print('RESULT A %s %s  max memory %.0f MB' % (what, 'CERTIFIED' if ok else 'NOT CERTIFIED', mem()))
