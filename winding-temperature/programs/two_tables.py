# Set two, tables (floating point), no common code with set one (only the file parameters.txt). Units hbar = k_B = J = 1.
# Differences: b_T by Newton's method; the diagonal of the Green function as an integral over the heat kernel (checked against a pseudo-inverse); the filter by a
# fast Fourier transform for N up to 2e6; kappa as a maximum over t and mu; searches of its own.
import numpy as np, os, resource
from math import sqrt, log, log1p, exp, pi, sin, tanh, cosh, ceil, atanh
from scipy.special import ive
from scipy.optimize import brentq, minimize_scalar
WATSON = 0.5054620197
def bT(U, T):
    a = U/4/T; y = sqrt(a) if a < 1 else a
    for _ in range(60): y -= (y*tanh(y)-a)/(tanh(y)+y/cosh(min(y, 300))**2)
    return tanh(y)/y
XG, WG = np.polynomial.legendre.leggauss(12); _g = {}
def Gslab(d, L, n, j):      # diagonal of the inverse Laplacian of n open layers times a periodic cross-section, layer j: integral of the heat kernel minus its limit
    if (d, L, n, j) in _g: return _g[d, L, n, j]
    m = min(L, n); ed = np.linspace(log(1e-10), log(3.*max(L, n)**2), 60); tot = 0.
    kr = np.arange(-(L//2)+1, L//2+1); kr = kr[abs(kr) <= 400]; er = 4*np.sin(pi*kr/L)**2; ko = np.arange(1, n if m <= 800 else min(n, 6400)); eo = 4*np.sin(pi*ko/2/n)**2; co = 2*np.cos(pi*ko*(j+.5)/n)**2
    for a, b in zip(ed[:-1], ed[1:]):
        t = np.exp((a+b)/2+(b-a)/2*XG); w = (b-a)/2*WG*t
        if t[-1] < m*m/3200 and m > 800: f = ive(0, 2*t)**d
        else: f = (np.exp(-np.outer(t, er)).sum(1)/L)**(d-1)*(1+np.exp(-np.outer(t, eo))@co)/n
        tot += (w*(f-1/(n*float(L)**(d-1)))).sum()
    _g[d, L, n, j] = tot; return tot
def kapp(x, b, c):          # maximum over t of the maximum over mu, by a bounded scalar search
    A = (b-x*x)/2
    if A <= c: return 0.0
    r = minimize_scalar(lambda t: -t*(sqrt(A)-sqrt(c/(1-t)))**2, bounds=(0, 1-c/A), method='bounded', options={'xatol': 1e-12}); return -r.fun
def lse(*v): m = max(v); return m+log(sum(exp(max(-700, z-m)) for z in v))
def CC(N, M, q):            # - sum ln(1 - q S)
    if N <= 2000000:
        ker = np.zeros(N); ker[:M] = 1/M; S = np.abs(np.fft.rfft(ker))**2; w = np.full(len(S), 2.); w[0] = 0
        if N % 2 == 0: w[-1] = 1
        return float(-(w*np.log1p(-q*np.minimum(S, 1))).sum())
    m = np.arange(1, 60*(N//M+1)); S = np.sinc(m*M/N)**2/np.sinc(m/N)**2; rest = N/M-1-2*S.sum(); return float(-2*np.log1p(-q*S).sum()+q*max(rest, 0)/(1-q*S[-(N//M+1):].max()))
class Case:
    def __init__(c, d, U, T, L, nu):
        c.d, c.U, c.T, c.L, c.N = d, U, T, L, int(nu)*L; c.A = float(L)**(d-1); c.b = bT(U, T); c.cs = T*Gslab(d, L, L, (L-L//2)//2); c.th = c.N*c.A*(log1p(sqrt(4*pi*T/U))+d/T)
    def tw(c, w): return c.A*c.N*(1-np.cos(2*pi*w/c.N)) if w/c.N > 1e-3 else 2*c.A*c.N*sin(pi*w/c.N)**2
    def barrier(c, x, M):   # (J/T) Gamma kappa for slabs of M layers, reference box of 2M layers
        cM = c.cs if 2*M == c.L else c.T*Gslab(c.d, c.L, 2*M, (2*M-M)//2); return 4*M*c.A*sin(pi/2/M)**2/c.T*kapp(x, c.b, cM)
    def lh(c, e): return log(2)-e*e*c.L**c.d*c.T/4/c.U
    def p0(c, a3, e3, q, M):
        assert a3 > 8/c.L and a3-e3 > 4/c.L and c.L <= 2*M <= c.N
        fail = c.N*(M-c.L//2+1)*exp(lse(-c.barrier(a3+e3, M), c.lh(e3))); C = CC(c.N, M, q); return 1-fail-2*sum(exp(min(9, max(-700, C-q*(a3-e3)**2*c.tw(w)/c.T))) for w in range(1, min(c.N//4, 300)))
    def life(c, a3, p0, de, ep, target=.01):    # a3 = None: thermal state
        U, T, L = c.U, c.T, c.L; l2 = 2/(de*de*c.L**c.d); lp = 0.
        if a3 is not None: sh = pi*L/2/c.N; assert a3-sh >= 4/L+de and a3-sh > 4/L+2*pi/c.N; lp = log(p0)-c.tw(1)/T
        lP = log(c.N)+lse(-c.barrier(4/L+2*de+ep, L//2), c.lh(ep)); e0 = exp(lP-lp)+sqrt(U*l2/4/T)*exp((lP-lp)/2); assert e0 < target
        return lp, lP, (log(target-e0)-(lP-lp)-.5*log(l2*(8*T*U*(1-lP+c.th)+4*U*U*l2)))/log(10)
    def current(c, lnp0, al, e, q, C=None):
        T, N, L = c.T, c.N, c.L; a = al-pi*L/2/N; lpk = lnp0-c.tw(1)/T
        if a-e <= 4/L or a <= 4/L+2*pi/N: return None
        x = log(N)+lse(-c.barrier(al+e, L//2), c.lh(e))-lpk
        if x > 0 or .01+exp(x) >= 1: return None
        ly = min(0., lse((CC(N, L//2, q) if C is None else C)-q*(a-e)**2*c.tw(2)/T, log(N)+c.lh(e))); sn = sin(2*pi/N); un = N*c.A*sn*sn
        return ((.99-exp(x))*(-ly)*T-T*log(2)-c.tw(1)+T*lpk)/un, (c.tw(1)-T*lpk)/un
    def best_current(c):
        r = [v[0] for q in (.05, .15, .35, .55, .75, .9) for C in [CC(c.N, c.L//2, q)] for e in (.0007, .002, .006, .015, .035, .07, .13, .22, .32) for al in np.arange(.05, .99, .03) for v in [c.current(0., al, e, q, C)] if v]; return max(r) if r else None
    def any_life(c):        # search of its own: is there a choice of parameters with a life for k = 1?
        for M in (c.L//2, c.L, 2*c.L, 4*c.L):
            if 2*M > c.N: continue
            for q in (.25, .45, .65, .85):
                for a3 in np.arange(.1, .95, .05):
                    for e3 in (.0007, .003, .01, .03, .08, .15, .25):
                        if a3 <= 8/c.L or a3-e3 <= 4/c.L or c.barrier(a3+e3, M) < log(c.N): continue
                        p = c.p0(a3, e3, q, M)
                        if p <= .02: continue
                        for de in (.0015, .006, .015, .04, .08):
                            for ep in (.0007, .003, .008, .015, .03, .06, .12, .2, .3):
                                try: return M, q, a3, e3, de, ep, c.life(a3, p, de, ep)
                                except AssertionError: pass
        return None
# test of the Green function against the pseudo-inverse of the matrix
n, L = 6, 4; P = 2*np.eye(n)-np.diag(np.ones(n-1), 1)-np.diag(np.ones(n-1), -1); P[0, 0] = P[-1, -1] = 1; C4 = 2*np.eye(L)-np.roll(np.eye(L), 1, 0)-np.roll(np.eye(L), -1, 0)
D = np.kron(P, np.eye(16))+np.kron(np.eye(n), np.kron(C4, np.eye(4))+np.kron(np.eye(4), C4)); e3 = abs(Gslab(3, L, n, 1)-np.linalg.pinv(D)[16, 16])
D = np.kron(P, np.eye(L))+np.kron(np.eye(n), C4); e2 = abs(Gslab(2, L, n, 1)-np.linalg.pinv(D)[L, L])
ed = np.linspace(log(1e-10), log(1e7), 120); wa = 2*(4*pi)**-1.5*1e7**-.5      # integral of the heat kernel of Z^3 at 0, with its tail
for a, b in zip(ed[:-1], ed[1:]): t = np.exp((a+b)/2+(b-a)/2*XG); wa += ((b-a)/2*WG*t*ive(0, 2*t)**3).sum()
print('GREEN difference from the pseudo-inverse %.1e %.1e ; integral over the zone %.7f, Watson/2 %.7f' % (e2, e3, wa, WATSON/2)); good = max(e2, e3) < 1e-6 and abs(wa-WATSON/2) < 1e-6
G3 = wa; star = lambda U, T: bT(U, T)-2*T*G3
for U in (.5, 1, 2, 3, 4, 5, 6, 7, 7.5): print('EDGE U=%g Tmax=%.5f' % (U, brentq(lambda T: star(U, T), .3, 2.2, xtol=1e-12)))
print('EDGE U=0 Tmax=%.5f Umax=%.5f' % (brentq(lambda T: star(1e-9, T), 1, 3, xtol=1e-12), 1e-3*brentq(lambda u: star(1e-3*u, 1e-3), 7000, 8000, xtol=1e-9)))
top = lambda U: minimize_scalar(lambda T: -star(U, T), bounds=(.01, 1.9), method='bounded', options={'xatol': 1e-10}); U1 = brentq(lambda U: -top(U).fun-.5, 1, 3)
print('WINDOW Umax=%.4f at T=%.4f ; Tmax=%.4f ; smallest T/U=%.4f' % (U1, top(U1).x, brentq(lambda T: star(1e-9, T)-.5, .5, 2), 1/brentq(lambda u: bT(u, 1.)-.5, 1, 50)))
for U in (.1, .5, 1, 1.5): x = top(U).x; print('WINDOW U=%g from %.4f to %.4f' % (U, brentq(lambda T: star(U, T)-.5, 1e-3, x), brentq(lambda T: star(U, T)-.5, x, 2)))
for U, T in ((.1, .1), (.1, .25), (.1, .5), (.1, .8), (.1, 1), (1, .1), (1, .25), (1, .5), (1, 1), (1, 1.5), (1, 1.8)):
    b = bT(U, T); c = T*G3; f = lambda lv: kapp(sqrt(.5)+pi/2/exp(lv), b, c)*exp(lv)-1; print('RATIO U=%g T=%g s=%.4f life=%.3f current=%.3f' % (U, T, b-2*c, 1/kapp(0, b, c), exp(brentq(f, 0, 25)) if f(25) > 0 else float('nan')))
for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'parameters.txt')):
    if l[0] == '#': continue
    key, *x = l.split(); x = [float(v) for v in x]
    if key == 'ROW':
        d, U, T, L, nu, a3, e3, q, M, de, ep, de2, ep2 = x; d, L, M = int(d), int(L), int(M); c = Case(d, U, T, L, nu); p = c.p0(a3, e3, q, M); r = c.life(a3, p, de, ep); n2 = ceil(2*pi**2*L**(d-2)/T); t = Case(d, U, T, L, n2); assert t.tw(1) <= T
        cu = c.best_current(); print('ROW %d %g %g %d %d | s=%.4f p0=%.4f lnp1=%.5f lnPZ=%.3f log10t1=%.3f | ratio2=%d log10t2=%.3f | current=%s' % (d, U, T, L, nu, c.b-2*c.cs, p, r[0], r[1], r[2], n2, t.life(None, 1, de2, ep2)[2], 'none' if cu is None else '%.4f' % cu), flush=True)
    elif key == 'FILM':
        U, T, L, de, ep = x; L = int(L); n2 = ceil(2*pi**2/T); c = Case(2, U, T, L, n2); print('FILM %g %g %d %d | s=%.4f log10t2=%.3f' % (U, T, L, n2, c.b-2*c.cs, c.life(None, 1, de, ep)[2]), flush=True)
    elif key == 'CUR':
        U, T, L, nu, a3, e3, q, M, de, ep, al, e, qc = x; L = int(L); c = Case(3, U, T, L, nu); p = c.p0(a3, e3, q, int(M)); r = c.life(a3, p, de, ep); lo, up = c.current(log(p), al, e, qc)
        print('CUR %g %g %d %d | sites=%.4g p0=%.4f log10t1=%.2f lower=%.4f upper=%.4f classical=%.3f limit=%.4f' % (U, T, L, nu, nu*L**3, p, r[2], lo, up, 2*pi*L/nu, 2*star(U, T)-1), flush=True)
    elif key == 'NOFILM':
        U, T = x; hit = None
        for L in (20, 24, 32, 48, 80, 150, 300, 800):
            c = Case(2, U, T, L, ceil(2*pi**2/T))
            for de in (.002, .004, .008, .015, .025, .04, .06, .09, .13):
                for ep in (.002, .004, .008, .015, .025, .035, .05, .07, .09, .11, .14, .18, .23, .28):
                    try: r = c.life(None, 1, de, ep)[2]
                    except AssertionError: continue
                    if r > 0: hit = L, de, ep, r
        print('NOFILM %g %g | found=%s' % (U, T, hit))
    elif key == 'EMPTY':
        d, U, T, L, nu = x; print('EMPTY %d %g %g %d %d | found=%s' % (d, U, T, L, nu, Case(int(d), U, T, int(L), nu).any_life()), flush=True)
for U, T in ((.1, .1), (.1, .5), (1, .5)):
    s = star(U, T); h = s*s/25; lo = brentq(lambda ln: sqrt(h*4*pi*(s-6*h)*ln)/8-38, 1, 1e9); print('CUBE U=%g T=%g lnn=%.4e log10L=%.4e cubed=%.4e' % (U, T, lo, lo/log(10), 3*lo/log(10)))
print('RESULT', 'PASS' if good else 'CHECK', 'maxrss MB %.0f' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
