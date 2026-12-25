# Program B.  Second, separately written certificate for e_0 and T_0.  Nothing is imported from program A.
# e_0: Ewald splitting along the column (error functions and incomplete Bessel integrals, rigorous quadrature of Arb).
# T_0: the comparison B(kappa) >= (4 pi/c) kappa^2 S(kappa)/rt is checked with the planar Green function S in Ewald form
#      (exponential integrals), pole terms treated together (Section 7, second representation); no remainder R_kappa is used there.
# usage: python -I -B cert_b.py [e0 | t0 | control | all]
import sys, math, resource
import numpy as np
from flint import arb, acb, ctx, fmpq
ctx.prec = 128
pi = arb.pi(); gam = arb.const_euler(); REL = 1e-11
F = fmpq
def U(x): return math.nextafter(float(arb(x).upper()), math.inf)
def D(x): return math.nextafter(float(arb(x).lower()), -math.inf)
def hull(a, b): return arb(a).union(arb(b))
def memcheck():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)
    if m > 1000: print('STOP memory', m); sys.exit(3)
    return m

# ---------------- columns: (r^2, kind, graph distance, coordinates (in sixths) in the basis a1,a2 of a layer)
def columns(typ, R):
    out = []; M = int(1.6*R)+3
    if typ in ('bct', 'st'):                         # square lattice of columns, graph distance |i|+|j|
        for i in range(-M, M+1):
            for j in range(-M, M+1):
                if 0 < i*i+j*j <= R*R:
                    if typ == 'bct': out.append((F(i*i+j*j, 2), (i+j) % 2, abs(i)+abs(j), 3*(i+j), 3*(i-j)))
                    else: out.append((F(i*i+j*j), 0, abs(i)+abs(j), 6*i, 6*j))
    else:                                            # honeycomb as a brick wall: bonds (x,y)-(x+1,y) and (x,y)-(x,y+1) for x+y even
        dist = {(0, 0): 0}; layer = [(0, 0)]
        for d in range(1, 3*R):
            new = []
            for x, y in layer:
                for z in ((x+1, y), (x-1, y), (x, y+1) if (x+y) % 2 == 0 else (x, y-1)):
                    if z not in dist: dist[z] = d; new.append(z)
            layer = new
        for (x, y), d in dist.items():
            odd = (x+y) % 2; r2 = (F(3, 4)*x*x + F(3*y-odd, 2)**2)/3       # unit a = sqrt(3) l
            if 0 < 3*r2 <= R*R: out.append((r2, odd, d, 3*x-3*y+odd, 6*y-2*odd))
    return out
GEO = {'bct': dict(deg=4, l=arb(F(1, 2)).sqrt(), edge=arb(F(1, 2)).sqrt(), th=pi/2, wr=arb(F(1, 2)), area=arb(1), cross=0., cover=arb(F(1, 2)), rho=arb(2)),
       'st': dict(deg=4, l=arb(1), edge=arb(1), th=pi/2, wr=arb(F(1, 2)).sqrt(), area=arb(1), cross=0., cover=arb(F(1, 2)).sqrt(), rho=arb(1)),
       'hex': dict(deg=3, l=arb(F(1, 3)).sqrt(), edge=arb(1), th=2*pi/3, wr=arb(F(1, 3)).sqrt(), area=arb(F(3, 4)).sqrt(), cross=.5, cover=arb(F(1, 3)).sqrt(), rho=2/arb(F(3, 4)).sqrt())}

# ---------------- static coupling of two columns: sum over heights z of d^2/dz^2 (1/r), split with erfc(alpha r)
def Jstat(r2, kind, c, tol=1e-16):
    al = 2/c; r2 = arb(r2); s = arb(0); g = 2*al/pi.sqrt()
    def short(z):
        R2 = r2+z*z; r = R2.sqrt(); e = (al*r).erfc(); G = g*(-al*al*R2).exp()
        p1 = -(e/R2 + G/r); p2 = 2*e/(R2*r) + G*(2/R2+2*al*al); t = z*z/R2
        return p2*t + p1/r*(1-t)
    H = 8
    if kind:
        for j in range(H): s += 2*short(c*(j+arb(F(1, 2))))
    else:
        s = short(arb(0)); 
        for j in range(1, H): s += 2*short(c*j)
    z = c*(H-1); rr = (r2+z*z).sqrt(); s += arb(0, U(8*(-al*al*rr*rr).exp()*(3/rr**3+g*(3/rr**2+2*al*al))))      # |z| beyond the cut
    for m in range(1, 8):
        k = 2*pi*m/c; A = k*k/(4*al*al); Bq = r2*al*al
        f = lambda w, an: (-acb(Bq)*(-2*w).exp() - acb(A)*(2*w).exp()).exp()
        I = acb.integral(f, 0, 3, rel_tol=tol, abs_tol=tol*1e-8).real + arb(0, U((-A*arb(6).exp()).exp()))
        s -= (4/c)*k*k*I*(-1 if (kind and m % 2) else 1)
    k = 16*pi/c; s += arb(0, U((8/c)*k*k*(-k*k/(4*al*al)).exp()))
    return s
def E0(typ, c, tol=1e-16, R=9):
    g = GEO[typ]; val = {}; cols = columns(typ, R); tot = arb(0); near = None
    for r2, kd, n, a, b in cols:
        key = (r2, kd)
        if key not in val: val[key] = Jstat(r2, kd, c, tol)
        if n == 1: near = val[key]
        else: tot += val[key].__abs__()*n/g['deg']
    k = 2*pi/c; al = 2/c; far = arb(0)       # r > R l: exponent r^2t^2+k^2/4t^2 >= 0.9 k r + 0.1 k^2/4t^2; short part <= 40 al^3 e^{-al^2 r^2}
    for j in range(R, R+40):
        r = j*g['l']; N = g['rho']*pi*(((j+1)*g['l']+g['cover'])**2-(j*g['l']-g['cover'])**2)
        far += N*arb(2*(j+1))/g['deg']*(2*(4/c)*k*k*(-arb('0.9')*k*r).exp()*(k*k/(40*al*al)).expint(1) + 400*al**3*(-al*al*r*r).exp())
    return near - tot - arb(0, U(2*far)), val

# ---------------- T_0
def Gshort(r2, x, s0):      # int_0^{s0} ds/(4 pi s) exp(-kappa^2 s - r^2/4s) as an alternating series, x = kappa^2 s0
    a = arb(r2)/(4*s0); t = arb(1); s = arb(0)
    for j in range(0, 22): s += t*a.expint(j+1); t = -t*x/(j+1)
    return (s + arb(0, U(abs(t)*a.expint(1)*2)))/(4*pi)
def BK(n, y): return arb(y.lower()).bessel_k(n).union(arb(y.upper()).bessel_k(n))      # decreasing functions
def g2(y): return (2+y*y)*BK(0, y) - 3*y*BK(1, y)
def g3(y): return 5*y*BK(0, y) - (2+y*y)*BK(1, y)
GT = None
def gtable():               # enclosures of g2 on the cells [i/50,(i+1)/50], 0.5 <= y <= 62, by the mean value form
    lo_, hi_ = np.zeros(3101), np.zeros(3101)
    for i in range(25, 3101): m = arb(F(2*i+1, 100)); y = hull(arb(F(i, 50)), arb(F(i+1, 50))); v = g2(m)+arb(0, U(abs(g3(y))*arb(F(1, 99)))); lo_[i], hi_[i] = D(v), U(v)
    return lo_, hi_
def absR(r2, kind, c, k1, k2, P=40):   # upper bound of |R_kappa(v)|/kappa^2 through the integral form (5.2), kappa in [k1,k2]
    global GT
    if GT is None: GT = gtable()
    r = arb(r2).sqrt(); a = 0.; b = 0.
    for m in range(1, 5):
        q = 2*pi*m/c; sg0 = -1 if kind and m % 2 else 1
        if D((q-k2)*r) > 45: break
        for i in range(P):
            w = (2*(P-i)-1)/(2.*P*P)       # int (1-t) dt over the piece
            for sg in (1, -1):
                y = r*hull(q+sg*k1*F(i, P), q+sg*k2*F(i+1, P)); u, v = int(D(y)*50*(1-1e-12)), int(U(y)*50*(1+1e-12))+1
                if v > 3100: b += w*1e-20; a -= w*1e-20; continue          # |g2(y)| < 1e-20 for y > 60
                mn, mx = GT[0][u:v].min(), GT[1][u:v].max(); a += w*(mn if sg0 > 0 else -mx); b += w*(mx if sg0 > 0 else -mn)
    y = (2*pi*m/c+(0 if D((2*pi*m/c-k2)*r) > 45 else 2*pi/c)-k2)*r
    return U(2/c*(arb(max(abs(a), abs(b))*(1+1e-9))+4*(3+5*y+y*y)*(-y).exp()))

class Cells:
    def __init__(s, typ, c, N, nK, s0, Rs=9):
        g = s.g = GEO[typ]; s.typ = typ; s.c = c; s.N = N; s.s0 = s0
        i, j = np.meshgrid(np.arange(-N//2 if typ == 'hex' else 0, N//2+1), np.arange(0, N//2+1), indexing='ij')      # q -> -q, and the mirror for square layers; s.i, s.j = i, j
        s.cols = columns(typ, Rs); P = 6*N
        co = np.array([float((2*pi*x/P).cos().mid()) for x in range(P)]); si = np.array([float((2*pi*x/P).sin().mid()) for x in range(P)])
        s.shell = {}                                                 # one table for all columns with the same distance and kind
        for r2, kd, _, a, b in s.cols:
            x = s.shell.setdefault((r2, kd), [0.*i, 0.*i, 0, 0.]); ph = (i*a+j*b) % P; x[0] += co[ph]; x[2] += 1; x[3] += (a*a+b*b)/36.
            if kd: x[1] += si[ph]
        s.co = np.array([x[0] for x in s.shell.values()]); s.si = np.array([x[1] for x in s.shell.values()]); s.nu = np.array([x[2] for x in s.shell.values()]); s.w2 = np.array([x[3] for x in s.shell.values()])
        s.kd = np.array([k[1] for k in s.shell])
        cr = g['cross']; det = 1-cr*cr                              # Gram matrix ((1,cr),(cr,1)); 60 degree basis for the honeycomb
        q2 = lambda x, y: (2*math.pi)**2*(x*x-2*cr*x*y+y*y)/det
        half = math.sqrt(max(q2(.5/N, .5/N), q2(.5/N, -.5/N))); s.K = []
        for a in range(-nK, nK+1):
            for b in range(-nK, nK+1):
                cen = np.sqrt(q2((i[:-1, :-1]+.5)/N+a, (j[:-1, :-1]+.5)/N+b)); hi = np.sqrt(np.maximum(np.maximum(q2(i[:-1, :-1]/N+a, j[:-1, :-1]/N+b), q2(i[1:, :-1]/N+a, j[1:, :-1]/N+b)), np.maximum(q2(i[:-1, 1:]/N+a, j[:-1, 1:]/N+b), q2(i[1:, 1:]/N+a, j[1:, 1:]/N+b))))*(1+1e-13)
                low = np.maximum(cen-half-1e-13, 0.); T = np.empty((5,)+cen.shape)
                for ix in np.ndindex(cen.shape):
                    uu = arb(float(hi[ix]))*c/2; T[0][ix] = U(uu.sinh()); T[1][ix] = U((uu/2).sinh()**2 if typ != 'st' else uu.sinh()**2); T[2][ix] = U((-arb(float(low[ix]))**2*s0).exp()) 
                    T[3][ix] = D(uu)
                    if typ == 'st': ul = arb(float(low[ix]))*c/2; T[4][ix] = D(ul*ul.coth()) if low[ix] > 1e-6 else 1.
                ph = (a*{'bct': 3, 'hex': -2, 'st': 0}[typ] + b*{'bct': 3, 'hex': 4, 'st': 0}[typ]) % 6
                s.K.append((hi, low, T, complex(math.cos(math.pi*ph/3), -math.sin(math.pi*ph/3))))
        s.lost = sum(8*m*math.exp(-(2*math.pi*(m-.5))**2*D(s0)) for m in range(nK+1, nK+40))*1.01
    def lam(s, k2):                                                 # lower bounds of the eigenvalues of B/kappa^2, term by term
        psi = k2*s.c/2; out = []; A = D(2*pi/s.g['area'])
        if s.typ == 'st':
            ss = psi.sin()**2; p = D(ss/k2**2); su = U(ss)
            for hi, low, T, ph in s.K: out.append((A*hi*np.sqrt(1+1/T[0]**2)*p/(T[1]+su), 0.))
        else:
            sp, sm = (psi/2).sin()**2, (psi/2).cos()**2; p = D(sp*sm/k2**2)
            for hi, low, T, ph in s.K: f = 2*A*hi/T[0]*p; out.append((f/(T[1]+U(sp)), f/(T[1]+U(sm))))
        return out
    def prepare(s, k1, k2, r0):
        s.l = s.pole = s.tab = None                                  # free the arrays of the previous interval
        s.l = s.lam(k2); p1, p2 = k1*s.c/2, k2*s.c/2; f = (p2.sin()/p2)**2; st = s.typ == 'st'; full = math.pi if st else 2*math.pi
        s1 = D(p1.sin()**2 if st else (p1/2).sin()**2); p1s = D(p1*p1); s1u = U(p1.sin()**2 if st else (p1/2).sin()**2); e = U((-k1*k1*s.s0).exp()); s.pole = []
        k1l, k2u = max(0., D(k1*k1)), U(k2*k2)
        for hi, low, T, ph in s.K:
            u2 = T[3]; third = (u2*u2+p1s)/((1 if st else 4)*(T[1]+s1u))*(1-1e-12); third = np.where(u2*u2+U(p2*p2) < full**2*.999, third, 0.)
            th = third*D(f)*(T[4] if st else u2/T[0])*(1-1e-12)
            s.pole.append((th, e*T[2]*(1+1e-12), (hi*hi+k2u)*(1+1e-12), (low*low+k1l)*(1-1e-12)))
        x1, x2 = k1*k1*s.s0, k2*k2*s.s0; gs = []
        # short part of G at both ends; it is smooth in x = kappa^2, second derivative int_0^{s0} s e^{-r^2/4s} ds/(4 pi) = s0^2 E_3(r^2/4s0)/(4 pi) at most
        ge = [[Gshort(r2, x, s.s0) for r2, kd in s.shell] for x in (x1, x2)]; cv = [U((x2-x1)**2/8*(arb(r2)/(4*s.s0)).expint(3)/(4*pi)) for r2, kd in s.shell]
        fac = 4*pi/s.c; sm = s.kd == 0; s.tab = []; top = 0.; cvn = np.array(cv)*U(fac); e2 = 0.
        for gs in ge:
            m = np.array([float((fac*x).mid()) for x in gs]); er = np.array([U(abs(fac*x-arb(float(y)))) for x, y in zip(gs, m)]); top = np.maximum(top, m+er); e2 = max(e2, float((er*s.nu).sum()))
            s.tab.append((np.tensordot(m[sm], s.co[sm], 1), np.tensordot(m[~sm], s.co[~sm], 1)+1j*np.tensordot(m[~sm], s.si[~sm], 1) if (~sm).any() else 0*s.co[0]))
        top = top+cvn; e2 += float((cvn*s.nu).sum())
        # diagonal constant: K0(kappa r0)/(2 pi I0) - E1(kappa^2 s0)/(4 pi), logarithms cancelled; upper bound on [k1,k2]
        y1, y2 = k1*r0, k2*r0; h = arb(0); t = arb(1); S = arb(0)
        for k in range(1, 25): h += arb(1)/k; t = t*(y2*y2/4)/(k*k); S += h*t
        ein = arb(0); t = arb(1)
        for k in range(1, 40): t = -t*x1/k; ein -= t/k
        s.diag = U(fac*(-(r0/2).log()-gam/2+s.s0.log()/2+(S+arb(0, 1e-12))/y1.bessel_i(0)-(ein+arb(0, 1e-12))/2)/(2*pi))
        s.cp = D(pi/s.c/s.g['area']*(4 if st else 8)); s.cpu = U(pi/s.c/s.g['area']*(4 if st else 8))
        Rl = 9*s.g['l']; farG = U(fac/(4*pi)*sum((s.g['rho']*pi*(j+2)**2*2*s.g['l']**2*(-(j*s.g['l'])**2/(4*s.s0)).exp() for j in range(9, 60)), arb(0)))
        s.err = e2*(1+1e-9) + farG + s.cpu*s.lost + 4*math.pi**2/(8*s.N**2)*float((top*s.w2).sum())*(1+1e-9) + REL*(float((top*s.nu).sum())+abs(s.diag)+1)
    def margin(s, rt):
        b = 0.; g = 0.
        for (hi, low, T, ph), (lp, lm), (th, ex, Wh, Wl) in zip(s.K, s.l, s.pole):
            n = rt*th-ex-1e-12
            with np.errstate(divide='ignore', over='ignore', invalid='ignore'):
                one = np.where(n >= 0, s.cp*n/Wh, s.cpu*n/Wl); two = np.where(Wl > 1e-9, rt*lp*(1-REL)-s.cpu*ex/Wl*(1+REL), -np.inf)
            p = np.maximum(one, two); p = np.where(np.isfinite(p), p, -1e200)          # no bound: counted as failure;
            q = rt*lm*(1-REL)
            if s.typ == 'st': b = b+p
            else: b = b+(p+q)/2; g = g+(p-q)/2*ph
        b = b-s.diag; bad = REL*(abs(b)+abs(g))+s.err; r = np.inf
        for x in ((slice(None, -1), slice(None, -1)), (slice(1, None), slice(None, -1)), (slice(None, -1), slice(1, None)), (slice(1, None), slice(1, None))):
            for d, o in s.tab:
                z = b-d[x]-abs(g-o[x])-bad
                if not np.isfinite(z).all(): return -math.inf
                r = min(r, float(z.min()))
        return r
    def beta(s):
        b = 0.; g = 0.
        for (hi, low, T, ph), (lp, lm) in zip(s.K, s.l):
            if s.typ == 'st': b = b+lp
            else: b = b+(lp+lm)/2; g = g+(lp-lm)/2*ph
        return float((b/((b-abs(g))*(b+abs(g)))).mean())*(1+1e-9)

def wall(g, k, w, n=400):      # upper bound of (1/2 pi)/int_0^w dt/((L+theta t)K0(kappa t)), lower sums on the grid w (j/n)^(3/2)
    s = arb(0); a = None
    for j in range(1, n+1):
        b = w*arb(F(j, n))**F(3, 2)
        if a is not None: s += (b-a)/((g['edge']+g['th']*b)*(k*a).bessel_k(0))
        a = b
    return U(1/(2*pi*s))

def Tzero(name, typ, c, fr, x0, Jx=0, N=128, n=100):
    if typ == 'hex': N = 48; n = 44
    g = GEO[typ]; e, val = E0(typ, c); e = e+Jx; r0 = fr*g['l']; w = g['wr']-r0; C = Cells(typ, c, N, 4 if typ == 'hex' else 2, c*c/6)
    far = {}; big = columns(typ, 13); rows = []; km = pi/c; ks = [arb(0)]+[km*arb(F(i, n)).sqrt()**3 for i in range(4, n+1)]
    for a, b in zip(ks[:-1], ks[1:]):
        C.prepare(a, b, r0); lo_, hi_ = 1., 40.
        if C.margin(1.) > 0: hi_ = 1.
        else:
            assert C.margin(hi_) > 0
            while hi_-lo_ > 2e-4: y = (lo_+hi_)/2; lo_, hi_ = (lo_, y) if C.margin(y) > 0 else (y, hi_)
        cache = {}; tail = 0.
        for r2, kd, d, _, _ in big:
            if d >= 3:
                if (r2, kd) not in cache: cache[(r2, kd)] = absR(r2, kd, c, a, b)
                tail += d*cache[(r2, kd)]/g['deg']
        q = 2*pi/c-b; tail += U(sum((g['rho']*pi*3*(2*j+1)*g['l']**2*arb(2*(j+1))/g['deg']*(8/c)*(3+5*q*j*g['l']+(q*j*g['l'])**2)*(-q*j*g['l']).exp() for j in range(13, 70)), arb(0)))
        rows.append((a, b, hi_, wall(g, b if not rows else a, w), 2*C.beta()*tail*(1+1e-9))); memcheck()
    top = 0.; I = arb(0)
    for a, b, rt, X, t in rows[:0:-1]: top = max(top, rt*X*(1+1e-12)+t); I += (b-a)*arb(top)
    a, b, rt, X, t = rows[0]; I += b*(arb(max(top, rt*X*(1+1e-12)+t))+arb(rt)*arb(X)/(b*w).bessel_k(0))
    La = I*c/pi*(1 if typ == 'st' else F(1, 2)); T = e*(2 if typ == 'st' else 1)/(arb(x0)+La)
    print('T0 %-26s >= %.5f   e0 >= %.6f  Lambda <= %.4f' % (name, D(T), D(e), U(La)))
    print('   kappa c/pi, rt, Xbar, tail: ' + '; '.join('%.3f %.3f %.3f %.3f' % (U(r[1]*c/pi), r[2], r[3], r[4]) for r in rows[::16])); sys.stdout.flush()
    return D(T)

LIST = [('bct c/a=0.8', 'bct', arb(F(4, 5)), F(3, 10), .26), ('bcc', 'bct', arb(1), F(7, 20), .32), ('bct c/a=1.2', 'bct', arb(F(6, 5)), F(2, 5), .24), ('fcc', 'bct', arb(2).sqrt(), F(2, 5), .09),
        ('Dy ethyl sulphate 7.04/13.91', 'hex', arb(F(704, 1391)), F(1, 2), .17), ('honeycomb c/a=0.5714', 'hex', arb(F(5714, 10000)), F(1, 2), .27)]
def do_e0():
    ok = True
    for name, typ, c, _, _ in LIST: v = E0(typ, c)[0]; ok &= D(v) > 0; print('e0 %-26s in [%.8f, %.8f]' % (name, D(v), U(v)))
    v = E0('st', arb(1))[0]; print('e0 simple cubic, minus Jx     in [%.8f, %.8f]' % (D(v), U(v)))
    for typ, a, end in (('bct', F(1, 4), F(8, 5)), ('hex', F(1, 5), F(142, 100))):   # program A treats smaller c/a by an exact inequality
        start = a; h = F(1, 50); n = 0; worst = 9.
        while a < end:
            b = min(end, a+h); x = D(E0(typ, hull(arb(a), arb(b)), 1e-5)[0])
            if x > 0: a = b; n += 1; worst = min(worst, x); h = h*F(5, 4)
            else: h = h/2
            if h < F(1, 10**6): ok = False; print('range', typ, 'FAILED at', a); break
        print('range %s %s <= c/a <= %s : %d intervals, smallest lower bound %.2e  %s' % (typ, start, end, n, worst, a == end)); sys.stdout.flush()
    return ok
def do_t0():
    ok = True
    for name, typ, c, fr, claim in LIST: T = Tzero(name, typ, c, fr, '1.3541' if typ == 'bct' else '1.963'); ok &= T >= claim; print('   claimed %.2f: %s' % (claim, T >= claim))
    T = Tzero('simple cubic, Jx=1', 'st', arb(1), F(3, 10), '1.3541', 1); ok &= T >= .73; print('   claimed 0.73: %s' % (T >= .73)); return ok
def do_control():
    x = [U(E0(t, c)[0]) for t, c in (('bct', arb(F(17, 10))), ('hex', arb(F(3, 2))), ('st', arb(1)))]; print('control: upper bounds of e_0: bct 1.70 %.4f, honeycomb 1.50 %.4f, simple cubic without exchange %.4f' % tuple(x))
    C = Cells('bct', arb(1), 48, 2, arb(F(1, 6))); C.prepare(pi/2, pi*F(21, 40), arb(F(7, 20))*GEO['bct']['l']); y = C.margin(1.05); print('control: comparison constant rt = 1.05 at kappa c/pi = 0.5 (bcc): margin %.4f' % y)
    return max(x) < 0 and y < 0
if __name__ == '__main__':
    what = sys.argv[1] if len(sys.argv) > 1 else 'all'; ok = True
    if what in ('e0', 'all'): ok &= do_e0()
    if what in ('t0', 'all'): ok &= do_t0()
    if what in ('control', 'all'): r = do_control(); print('control rejected:', r); ok &= r
    print('RESULT B %s %s  max memory %.0f MB' % (what, 'CERTIFIED' if ok else 'NOT CERTIFIED', memcheck()))
