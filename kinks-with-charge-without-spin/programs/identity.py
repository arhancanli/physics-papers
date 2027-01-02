"""Test of the identity and of the sum rule for the Toda-Peierls chain, on random chains. Floating point: a test, not a proof.
Needs numpy. Uses only the definitions in Sections 1 to 4 of the paper."""
import sys, resource
import numpy as np
pi = np.pi
y = np.arange(-45, 45.001, .05); S = np.exp(y); WS = .05*S            # integral over s in (0,oo), s = exp(y)
gx, gw = np.polynomial.legendre.leggauss(80)
class Par:
    def __init__(p, al, be):
        p.al, p.be = al, be; p.a = (al*al+be*be)/2; p.b = (be*be-al*al)/4; p.X = (al+be)/2; p.Y = (be-al)/2
        p.rho = np.sqrt((S*S+al*al)*(S*S+be*be))
        p.kappa = 2/pi*np.sum(WS/p.rho)
        p.P = 2/pi*np.sum(WS*4*p.b**2/(p.rho*(S*S+p.a+p.rho)))         # = (s^2+a)/rho - 1 without cancellation
    def I(p, m): return np.sum(WS/(p.rho*(S*S+m)))                    # integral of 1/(rho (s^2+m))
    def G(p, w):
        """energy of a level w below the band, 0 <= w <= al"""
        if w >= p.al: return 0.
        f0 = np.arcsin(max(w, 0)/p.al); f = (pi/2-f0)/2*gx+(pi/2+f0)/2; v = p.al*np.sin(f)
        g = [vv*np.sqrt(max((p.al**2-vv**2)*(p.be**2-vv**2), 0))*p.I(vv*vv) for vv in v]
        return 4/pi*np.sum(gw*(pi/2-f0)/2*p.al*np.cos(f)*np.array(g))
    def Gplus(p, m):
        t = (gx+1)/2*np.sqrt(m-p.be**2); mm = p.be**2+t*t
        return 2/pi*np.sum(gw/2*np.sqrt(m-p.be**2)*2*t*np.sqrt((mm-p.al**2)*(mm-p.be**2))*np.array([p.I(q) for q in mm]))
    def Ek(p): return p.G(0.)/2
    def Epol(p):
        lo, hi = 0., p.al                                              # G(w)+w is convex where it matters: golden section
        g = (5**.5-1)/2
        for _ in range(60):
            c, d = hi-g*(hi-lo), lo+g*(hi-lo)
            if p.G(c)+c < p.G(d)+d: hi = d
            else: lo = c
        return p.G(lo)+lo, lo
    def estar(p):
        """energy of the dimer chain per site at half filling"""
        k = (np.arange(4000)+.5)*pi/4000
        return (p.kappa*p.a-p.P*np.log(p.b)-2*np.mean(np.sqrt(p.a+2*p.b*np.cos(k))))/2
def jac(x):
    """x = bonds 1..2N of an open piece; M on the even sites 2,4,..,2N-2"""
    d = x[0:-2:2]**2+x[1:-1:2]**2; o = x[1:-3:2]*x[2:-2:2]
    return d, o
def energy(p, x, x0, P=None):
    P = p.P if P is None else P
    d, o = jac(x); d0, o0 = jac(x0)
    m, U = np.linalg.eigh(np.diag(d)+np.diag(o, 1)+np.diag(o, -1)); m0, U0 = np.linalg.eigh(np.diag(d0)+np.diag(o0, 1)+np.diag(o0, -1))
    m = np.maximum(m, 0)
    E = p.kappa*np.sum(d-d0)-P*np.sum(np.log(o/o0))-2*np.sum(np.sqrt(m)-np.sqrt(m0))
    D = (U*np.sqrt(m))@U.T-(U0*np.sqrt(m0))@U0.T; r = o/o0
    J = P*np.sum(r-1-np.log(r))+np.sum(((U0/np.sqrt(np.sqrt(m0)))@(U0.T@D))**2)
    return E, J, m, d, o
def sumrule(p, d, o, m):
    """right side: reflected waves + levels below and above the band"""
    i0 = np.nonzero((abs(d-p.a) > 1e-13) | (abs(np.append(o, p.b)-p.b) > 1e-13))[0]; lo, hi = i0[0]-3, i0[-1]+4
    def alpha(th):                                                     # u_i = e^{-i th i} on the left, al e^{-i th i}+be e^{i th i} on the right
        u1, u2 = np.exp(-1j*th*lo), np.exp(-1j*th*(lo+1)); c = p.a+2*p.b*np.cos(th)
        for i in range(lo+1, hi): u1, u2 = u2, ((c-d[i])*u2-o[i-1]*u1)/o[i]
        al = (u2*np.exp(1j*th*(hi-1))-u1*np.exp(1j*th*hi))/(-2j*np.sin(th)); be = (u2-al*np.exp(-1j*th*hi))*np.exp(-1j*th*hi)
        return al, be
    g = np.linspace(0, pi, 20001)[1:-1]; v = abs(alpha(g)[0]); k = np.nonzero((v[1:-1] < v[:-2]) & (v[1:-1] < v[2:]))[0]+1
    A, B, r = g[k-1], g[k+1], (5**.5-1)/2                               # cut the integral at the minima of |alpha| (narrow resonances)
    for _ in range(70):
        c, e = B-r*(B-A), A+r*(B-A); q = abs(alpha(c)[0]) < abs(alpha(e)[0]); B = np.where(q, e, B); A = np.where(q, A, c)
    cut = np.concatenate([[0], (A+B)/2, [pi]]); h = .02; t = np.arange(-3.2, 3.2+h/2, h); z = pi/2*np.sinh(t); sm = 1/(1+np.exp(2*abs(z))); wt = h*pi*np.cosh(t)*sm*(1-sm); wave = un = 0
    for l, u in zip(cut[:-1], cut[1:]):
        th = np.where(t < 0, l+(u-l)*sm, u-(u-l)*sm); al, be = alpha(th); ok = (th > 1e-9) & (th < pi-1e-9)
        Om = 8*p.b**2*np.sin(th)**2/pi*((WS/p.rho)@(1/(S[:, None]**2+p.a+2*p.b*np.cos(th)[None, :])))
        wave += np.sum((wt*(u-l)*Om*np.log(abs(al)))[ok])/pi; un = max(un, np.max((abs(abs(al)**2-1-abs(be)**2)/abs(al)**2)[ok & (np.sin(th) > 1e-4)]))
    lev = sum(p.G(np.sqrt(q)) for q in m if q < p.al**2*(1-1e-9)); up = sum(p.Gplus(q) for q in m if q > p.be**2*(1+1e-9))
    return wave, lev, up, un
def dimer(p, N): x = np.empty(2*N); x[0::2] = p.X; x[1::2] = p.Y; return x
def kink(p, N, xi):
    """explicit kink A -> B, bonds 1..2N"""
    lam = np.log(p.X/p.Y); i = np.arange(1, N+1); x = np.empty(2*N)
    lc = lambda q: np.logaddexp(q*lam, -q*lam)
    x[1::2] = np.sqrt(p.b*np.exp(lc(i+1-xi)-lc(i-xi))); x[0::2] = np.sqrt(p.b*np.exp(lc(i-1-xi)-lc(i-xi)))
    return x
if __name__ == "__main__":
    bad = 0; rng = np.random.default_rng(20270102)
    def line(name, a, b, tol, want=True):
        global bad
        ok = (abs(a-b) < tol) == want; bad += not ok
        print(f"{name:58s} {a:+.10f} {b:+.10f} {'ok' if ok else 'WRONG'}{'' if want else ' (control: must differ)'}", flush=True)
    p = Par(.7, 5.)
    for r in (.02, .1, .14, .3, .6):
        q = Par(r, 1.); e, w = q.Epol(); print(f"al/be {r:.2f}: kappa {q.kappa:.6f} P {q.P:.6f} E_k/al {q.Ek()/r:.5f} (2/pi {2/pi:.5f})  E_pol/al {e/r:.5f} (2 sqrt2/pi {2*2**.5/pi:.5f}) level/al {w/r:.4f}")
    e, w = p.Epol(); print(f"al .7 eV, be 5 eV: E_k {p.Ek():.4f} E_pol {e:.4f} 2(E_pol-E_k) {2*(e-p.Ek()):.4f} eV")
    g = np.array([p.G(w) for w in np.linspace(0, .7, 141)]); f = g+2*np.linspace(0, .7, 141); bad += not np.all(np.diff(f) > 0); print("G(w)+2w increasing on a grid of 141 points:", bool(np.all(np.diff(f) > 0)))
    lam, d2 = 2.5/4.1, lambda x: (2*p.kappa*x*x+p.P)*(4.1/2.5)**2        # x = exp(-l/lam): d^2/dl^2 [W(x(l)) - r x(l)] at W'(x) = r, slope 4.1 eV/A at 2.5 eV
    print(f"constants of 1980 (2.5 eV, 4.1 eV/A, 21 eV/A^2): long minus short bond {lam*np.log(p.X/p.Y):.3f} A along the axis, hoppings {p.X} {p.Y} eV; stiffness of a bond {d2(p.Y):.1f} (long) {d2(p.b**.5):.1f} (mean) {d2(p.X):.1f} (short) eV/A^2")
    N = 400
    for c in range(10):
        q = Par(rng.uniform(.3, 1.), rng.uniform(1.3, 3.)); x0 = dimer(q, N); x = x0.copy(); K = rng.integers(3, 15)
        x[N:N+K] *= np.exp(rng.normal(0, .6, K))
        if c > 6: x[N-1:N+12] = x[N-1:N+12][::-1]                       # a pair of kinks inside
        E, J, m, d, o = energy(q, x, x0); wv, lv, up, un = sumrule(q, d, o, m); n = np.sum(m < q.al**2*(1-1e-9)), np.sum(m > q.be**2*(1+1e-9))
        line(f"chain {c}: energy, squares ({n[0]} levels below, {n[1]} above)", E, J, 1e-9); line("         energy, sum rule", E, wv+lv+up, 2e-7); bad += un > 1e-6
        if c < 2:
            E2, J2 = energy(q, x, x0, 1.01*q.P)[:2]; line("         pull P wrong by 1 per cent", E2, J2, 1e-6, False); line("         levels left out", E, wv, 1e-6, False)
    q = Par(.6, 2.); k = kink(q, N, N/2+.37); x0 = dimer(q, N); d, o = jac(k); print("explicit kink: M = M_0, largest error", max(abs(d-q.a).max(), abs(o-q.b).max()), "; J(M) = 0 at any place xi")
    k2 = k.copy(); k2[:40] = np.tile([q.X, q.Y], 20); k2[-40:] = np.tile([q.Y, q.X], 20); xs = np.append(k2[1:], k2[-2]); E, J, m, d, o = energy(q, xs, np.append(x0[1:], x0[-2])); line("kink seen from the other sublattice: J, G(0)", J, q.G(0), 1e-9)
    print("peak MB", round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)); print("identity.py:", "ALL OK" if not bad else f"{bad} WRONG"); sys.exit(bool(bad))
