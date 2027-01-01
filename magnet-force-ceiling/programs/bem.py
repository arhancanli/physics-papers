# Boundary elements in two dimensions, periodic in x (period P), mu0 = J = h = 1: shaped superconductors below s = 0 against free magnet patterns.
# Galerkin: every discrete current is a real current inside the body, so the theorems apply to it exactly, up to quadrature.
# usage: bem.py shapes | beyond | history
import numpy as np, sys, math, resource
rng = np.random.default_rng(3)
def phi(r): return (r/(1+r))**2*(1+r)**(-2/r)
def seg(x, s, closed=True):                    # elements of a polygon / curve
    x, s = np.asarray(x, float), np.asarray(s, float)
    if closed: x, s = np.append(x, x[0]), np.append(s, s[0])
    return np.stack([x[:-1], s[:-1], x[1:], s[1:]], 1)
LE = 1.                                        # largest element, set by the caller (wave/36)
def side(p, q, n=0):
    n = max(8, math.ceil(np.pi/2*math.hypot(q[0]-p[0], q[1]-p[1])/LE)); u = (1-np.cos(np.pi*np.arange(n)/n))/2; return p[0]+(q[0]-p[0])*u, p[1]+(q[1]-p[1])*u
def poly(c, n=0):                               # corners -> elements graded towards the corners
    X = [side(c[i], c[(i+1) % len(c)]) for i in range(len(c))]; return seg(np.concatenate([a for a, _ in X]), np.concatenate([b for _, b in X]))
def block(x0, w, t, top=0., tilt=0., n=22):
    c = np.array([[-w/2, 0], [w/2, 0], [w/2, -t], [-w/2, -t]]); R = np.array([[math.cos(tilt), -math.sin(tilt)], [math.sin(tilt), math.cos(tilt)]]); c = c@R.T
    c[:, 1] += top-c[:, 1].max(); c[:, 0] += x0; return poly(c, n)
def disc(x0, R, n=90): a = 2*np.pi*np.arange(n)/n; return seg(x0+R*np.cos(a), -R+R*np.sin(a))
def open_curve(f, P, n=110): x = np.linspace(0, P, n+1); return seg(x, f(x), False)
GX, GW = np.polynomial.legendre.leggauss(6); GX, GW = GX/2, GW/2
class Body:                                     # unknowns: total current of every element; no net current in a body
    def __init__(s, bodies, P):
        e = np.concatenate(bodies); s.P = P; s.x = (e[:, 0]+e[:, 2])/2; s.s = (e[:, 1]+e[:, 3])/2; tx, ts = e[:, 2]-e[:, 0], e[:, 3]-e[:, 1]; l = s.l = np.hypot(tx, ts); N = s.N = len(l); s.px = s.x[:, None]+tx[:, None]*GX; s.ps = s.s[:, None]+ts[:, None]*GX; tx, ts = tx/l, ts/l; G = np.zeros((N, N))
        for g in range(6):                      # inner integral exact, outer by Gauss
            dx, ds = s.px[:, g, None]-s.x[None], s.ps[:, g, None]-s.s[None]; a = dx*tx+ds*ts; d = abs(-dx*ts+ds*tx)
            for sg in (1, -1): u = sg*l/2-a; G += GW[g]*sg*(.5*u*np.log(u*u+d*d+1e-300)-u+d*np.arctan2(u, d+1e-300))/l
        np.fill_diagonal(G, np.log(l)-1.5); G = (G+G.T)/2
        dx, ds = s.x[:, None]-s.x[None], s.s[:, None]-s.s[None]; r2 = dx**2+ds**2; q = 2*np.cosh(2*np.pi*ds/P)-2*np.cos(2*np.pi*dx/P); np.fill_diagonal(q, 1); np.fill_diagonal(r2, 1); near = .5*np.log(q/r2); np.fill_diagonal(near, math.log(2*np.pi/P))
        s.L = -(G+near)/(2*np.pi); wrap = abs(dx) > P/2
        if wrap.any():                          # neighbours across the period: use the nearest image for the exact part
            sh = np.where(dx > P/2, P, np.where(dx < -P/2, -P, 0.)); G2 = np.zeros((N, N))
            for g in range(6):
                dX, dS = s.px[:, g, None]-s.x[None]-sh, s.ps[:, g, None]-s.s[None]; a = dX*tx+dS*ts; d = abs(-dX*ts+dS*tx)
                for sg in (1, -1): u = sg*l/2-a; G2 += GW[g]*sg*(.5*u*np.log(u*u+d*d+1e-300)-u+d*np.arctan2(u, d+1e-300))/l
            G2 = (G2+G2.T)/2; r3 = (dx-sh)**2+ds**2; np.fill_diagonal(r3, 1); s.L = np.where(wrap, -(G2+.5*np.log(q/r3))/(2*np.pi), s.L)
        nb = len(bodies); C = np.zeros((N, nb)); i = 0
        for j, b in enumerate(bodies): C[i:i+len(b), j] = 1; i += len(b)
        s.C = C; s.nb = nb; s.M = np.block([[s.L, -C], [C.T, np.zeros((nb, nb))]])
    def avg(s, k, x0=0.): w = (np.exp(s.ps[:, :, None]*k+1j*(s.px-x0)[:, :, None]*k)*GW[None, :, None]).sum(1); return w.imag, w.real
    def form(s, k):                             # force on the magnets = beta' S beta; s.q = largest eigenvalue of the normalised energy form (theorem: <= 1)
        S, Cc = s.avg(k); A = -np.hstack([S/k, Cc/k]); B = -np.hstack([S, Cc]); sol = np.linalg.solve(s.M, np.vstack([-A, np.zeros((s.nb, A.shape[1]))]))[:s.N]; kk = np.sqrt(np.concatenate([k, k])); Q = -(A*kk).T@(sol*kk)/s.P; s.q = np.linalg.eigvalsh((Q+Q.T)/2)[-1]; return -sol.T@B
class Mag:                                      # cells in 1 < s < 1+D, width W centred in the period
    def __init__(s, P, D, Nx, Ns, W=None):
        W = W or P; s.k = 2*np.pi/P*np.arange(1, min(int(8*P/2/np.pi)+2, 100)); e = np.linspace(1, 1+D, Ns+1); dx = W/Nx; s.xc = P/2-W/2+(np.arange(Nx)+.5)*dx
        ex = 2/P*np.exp(-1j*np.outer(s.k, s.xc))*dx*np.sinc(s.k*dx/2/np.pi)[:, None]; es = (np.exp(-np.outer(s.k, e[:-1]))-np.exp(-np.outer(s.k, e[1:])))/2
        V = (ex[:, :, None]*es[:, None, :]).reshape(len(s.k), -1); s.X = np.block([[-V.imag, V.real], [V.real, V.imag]]); s.n = V.shape[1]; s.Ns = Ns   # beta = V (M_s + i M_x); order (M_x, M_s)
    def best(s, S, starts):                     # monotone ascent over unit vectors: m <- normalise((T + shift) m)
        T = s.X.T@((S+S.T)/2)@s.X; lo = np.linalg.eigvalsh(T)[0]; T[np.diag_indices_from(T)] += max(0, -lo)*1.01; sh = max(0, -lo)*1.01*s.n; top = -1
        for th in starts:
            m = np.concatenate([np.cos(th), np.sin(th)]); f = -1
            for _ in range(600):
                g = T@m; q = np.hypot(g[:s.n], g[s.n:]); f2 = m@g-sh; m = np.concatenate([g[:s.n]/q, g[s.n:]/q])
                if f2-f < 1e-8*abs(f2): break
                f = f2
            if f2 > top: top, bm = f2, m
        return top, bm
    def halbach(s, k): t = np.repeat(k*s.xc, s.Ns); return [t, -t]
    def rand(s): return rng.uniform(0, 2*np.pi, s.n)
def family(P, lam):
    F = {'flat': [open_curve(lambda x: 0*x, P)]}
    for a in (.5, .8, .97):
        for c in (.05, .3): F['comb of blocks, width %.2f thickness %.2f' % (a, c)] = [block(P/2, a*P, c*lam)]
    for n in (3, 5): F['%d slits' % n] = [block((i+.5)*P/n, .93*P/n, .3*lam, n=14) for i in range(n)]
    for t in (10, 30): F['tilted %d degrees' % t] = [block(P/2, .7*P, .2*lam, tilt=math.radians(t))]
    F['round rod'] = [disc(P/2, .4*P)]; F['wavy surface'] = [open_curve(lambda x: -.06*lam*(1-np.cos(2*np.pi*x/P)), P)]
    F['comb with a base'] = [poly([(0.1*P, -.3*lam), (0.1*P, 0), (.45*P, 0), (.45*P, -.15*lam), (.55*P, -.15*lam), (.55*P, 0), (.9*P, 0), (.9*P, -.3*lam)], 12)]
    F['two grains'] = [block(.27*P, .48*P, .2*lam), block(.76*P, .44*P, .1*lam, tilt=.03)]
    return F
def shapes():
    global LE; top = 0; gain = 0; qm = 0
    for r in (1., 5., 9.):
        k0 = math.log(1+r)/r; lam = 2*np.pi/k0; LE = lam/36
        for c in (1, 2):
            P = c*lam; m = Mag(P, r, 48*c, 6); plain = np.repeat(np.where((m.xc % lam) < lam/2, np.pi/2, -np.pi/2), 6); pm = m.X@np.concatenate([np.cos(plain), np.sin(plain)]); res = []; ff = None
            for name, b in family(P, lam).items():
                bo = Body(b, P); S = bo.form(m.k); qm = max(qm, bo.q); f, _ = m.best(S, m.halbach(k0)+[m.rand()]); pf = pm@S@pm; ff = ff or pf; res.append((f/(P*phi(r)), pf/ff, name))
            a, g = max(res), max(res, key=lambda q: q[1]); top = max(top, a[0]); gain = max(gain, g[1])
            print('r %d, period %d waves, %d shapes: flat %.4f of the ceiling; best %.4f (%s); next %.4f (%s); plain blocks gain most, %.4f, from: %s' % (r, c, len(res), res[0][0], a[0], a[2], sorted(res)[-2][0], sorted(res)[-2][2], g[1], g[2]), flush=True)
        W = 2*lam; P = 3.5*W; m = Mag(P, r, 72, 5, W); o = []
        for w in (.6, 1., 1.6):
            S = Body([block(P/2, w*W, .4*lam, n=40)], P).form(m.k); f, _ = m.best(S, m.halbach(k0)+[m.rand()]); o.append(f/(W*phi(r)))
        print('   magnets two waves wide, block %s times as wide: %s of the ceiling' % ('.6, 1, 1.6', ' '.join('%.4f' % q for q in o)), flush=True); top = max(top, *o)
    print('largest eigenvalue of the energy form over all shapes %.5f (theorem: at most 1)' % qm)
    for w, D in ((2., 2.), (4., 2.)):           # one plain vertical magnet: a shape can help a GIVEN pattern
        LE = .12; P = 40.; m = Mag(P, D, 16, 4, w); pm = m.X@np.concatenate([np.zeros(m.n), np.ones(m.n)]); o = []
        for q in (.8, 1., 1.15, 1.4, 2.5, 8.): S = Body([block(P/2, q*w, 1.5)], P).form(m.k); o.append(pm@S@pm/(w*phi(D)))
        print('one vertical magnet %g wide, %g thick, superconducting block .8 1 1.15 1.4 2.5 8 times as wide: %s of the ceiling; best over widest %.4f' % (w, D, ' '.join('%.4f' % q for q in o), max(o)/o[-1]), flush=True)
    # controls
    r = 5.; k0 = math.log(6)/r; P = 2*np.pi/k0; LE = P/36; m = Mag(P, r, 48, 6); S = Body([open_curve(lambda x: 0*x+.3, P)], P).form(m.k); f, _ = m.best(S, m.halbach(k0)); print('largest %.4f; control 1, superconductor 0.3 h above its plane: %.3f (must exceed 1)' % (top, f/P/phi(r)))
    for nm in ('flat', 'two grains', 'round rod'):
        b = m.X@np.concatenate([np.cos(m.halbach(k0)[0]), np.sin(m.halbach(k0)[0])]); b2 = m.X@np.concatenate([np.cos(m.halbach(k0)[1]), np.sin(m.halbach(k0)[1])]); b = b if b@b > b2@b2 else b2
        S = Body(family(P, P)[nm], P).form(m.k); n = len(m.k); q = []
        for a in (0, .25, .5):
            ph = np.exp(-1j*m.k*a*P); z = (b[:n]+1j*b[n:])*ph; z = np.concatenate([z.real, z.imag]); q.append((z-b)@S@z/P/phi(r))
        print('control 2, %s, flux frozen in at the same gap, then moved 0, 1/4, 1/2 wave: %s of the ceiling (the last must exceed 1, never 2)' % (nm, ' '.join('%.4f' % t for t in q)), flush=True)
def beyond():
    global LE                                   # is 9.067 a limit of the method? free patterns and random shapes for thicker magnets
    for r in (10., 13., 16.):
        k0 = math.log(1+r)/r; lam = 2*np.pi/k0; LE = lam/30; best = (0,); L = math.log(1+r); p = L/r; t = np.linspace(.3005, 4, 3701); x = (2*t-1)*L; H = t*(t+1)**2/4*np.exp(-2*(t-1)*p)*(1-np.exp(-x))/x*L/(1-np.exp(-L))
        for q in (1., 1.06, .94):
            P = q*lam; m = Mag(P, r, 56, 6)
            fam = list(family(P, lam).items())
            for _ in range(14):
                w = rng.uniform(.2, .6, 2); w *= rng.uniform(.8, .99)/w.sum(); th = rng.uniform(.03, .4, 2)*lam; g0 = (1-w.sum())/2; fam.append(('random pair %.2f %.2f' % tuple(w), [block((g0/2+w[0]/2)*P, w[0]*P, th[0]), block((1-g0/2-w[1]/2)*P, w[1]*P, th[1], top=-rng.choice([0, .05])*lam)]))
            fl = None
            for nm, b in fam:
                f, _ = m.best(Body(b, P).form(m.k), [m.halbach(2*np.pi/P)[0], m.halbach(2*np.pi/P)[1], m.rand()]); f /= P*phi(r); fl = fl or f
                if nm != 'flat' and f > best[0]: best = (f, nm, q, fl)
        print('r %d: proved bound for any shape at most %.4f of the flat ceiling; best of %d shaped superconductors with free patterns %.4f (%s, period %.2f; flat there %.4f)' % (r, H.max(), 3*(len(fam)-1), *best), flush=True)
def history():
    k = np.array([1., 3.]); P = 2*np.pi; nx, nd = 40, 8; dep = 2.5*(np.arange(nd)/(nd-1))**2; th = np.gradient(dep); th[0] = dep[1]/2; th[-1] /= 2
    for name, slit in (('uniform', 0), ('cut by 4 slits', 10)):
        els = []; vol = []
        for j, d in enumerate(dep):
            e = np.linspace(0, P, nx+1); E = np.stack([e[:-1], 0*e[1:]-d, e[1:], 0*e[1:]-d], 1)
            if slit: E = E[np.arange(nx) % slit != 0]
            els.append(E); vol += [th[j]]*len(E)
        b = Body([np.concatenate(els)], P); N = b.N; v = np.array(vol)*b.l; K = b.L+30.; cache = {x0: b.avg(k, x0) for x0 in (0, np.pi)}
        def AB(beta, x0=0): S, C = cache[x0]; return -(S/k)@beta.real-(C/k)@beta.imag, -S@beta.real-C@beta.imag
        for pn, be in (('one wave', np.array([1., 0j])), ('two waves 1:1', np.array([1., 1.]))):
            f0 = (abs(be)**2).sum(); z = np.linspace(0, 40, 40001); SS = lambda q: .5*(k*abs(be)**2*np.exp(-2*np.outer(np.atleast_1d(q), k))).sum(1); g = np.sqrt(SS(z)); bd = 2*g[0]*((g[1:]+g[:-1])/2*np.diff(z)).sum()
            hs = np.linspace(6, 0, 61); rho = .02*np.trace(K-30.)/N; Ri = np.linalg.inv(K+rho*np.eye(N)); out = []; mx = 0
            for jc in (.1, .3, 1., 3., 30.):
                I = np.zeros(N); A0 = 0*I; u = 0*I
                for q in hs:
                    A, B = AB(be*np.exp(-k*q)); c = A-A0-K@I; zz = I; u[:] = 0
                    for _ in range(250): y = Ri@(rho*(zz-u)-c); zz = np.clip(y+u, -jc*v, jc*v); u += y-zz
                    I, A0 = zz, A; mx = max(mx, -(I@B)/P/(abs(be*np.exp(-k*q))**2).sum())
                out.append(-(I@B)/P/f0)
            oh = []
            for sp in (.1, 1., 10., 100.):      # ohmic: resistivity 1, approach speed sp (units of rho/(mu0 h))
                dt = .03/sp; Ri2 = np.linalg.inv(K+np.diag(dt/v)); I = np.zeros(N); A0 = 0*I
                for q in np.linspace(6, 0, 201):
                    A, B = AB(be*np.exp(-k*q)); I = Ri2@(K@I-(A-A0)); A0 = A; mx = max(mx, -(I@B)/P/(abs(be*np.exp(-k*q))**2).sum())
                oh.append(-(I@B)/P/f0)
            A, B = AB(be); A1, B1 = AB(be, np.pi); I = -np.linalg.solve(K, A1-A); ctl = -(I@B1)/P/f0
            print('%s, %s: force/ideal, critical current .1 .3 1 3 30: %s | ohmic, speed .1 1 10 100: %s | largest on the way %.4f, proved bound %.4f | control cooled in the field and moved half a wave: %.3f' % (name, pn, ' '.join('%.3f' % q for q in out), ' '.join('%.3f' % q for q in oh), mx, bd/f0, ctl), flush=True)
globals()[sys.argv[1]]()
print('peak MB %.0f' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
