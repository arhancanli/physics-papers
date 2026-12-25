# Program B, parts 1 and 2 (paper, Sections 4 to 6): written separately from program A, no shared code. Double precision intervals with
# outward rounding (numpy, nextafter); power series instead of matrices:
# X = (xi+1)^s e^{-p xi} sum g_n v^n, v = (xi-1)/(xi+1), s = R/p - 1;  Y = sum c_k eta^{2k}. The signs of the coefficients decide M<=A, M>=A, N<=A, N>=A.
# Usage: b_grid.py left | right A B | mid A B N | point R
import os, sys, time, resource
import numpy as np
np.seterr(all='ignore')
def mem():
    """peak memory in bytes; stops the program above MEMLIMIT_MB megabytes if that variable is set"""
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*(1 if sys.platform == 'darwin' else 1024)
    if m > 1e6*float(os.environ.get('MEMLIMIT_MB', 'inf')): print('RESULT stopped by the memory limit FAIL'); sys.exit(3)
    return m/1e6
dn = lambda x: np.nextafter(x, -np.inf); up = lambda x: np.nextafter(x, np.inf)
class I:
    __slots__ = ('a', 'b')
    def __init__(s, a, b=None): s.a = np.asarray(a, float); s.b = s.a if b is None else np.asarray(b, float)
    def __add__(s, o): o = I.of(o); return I(dn(s.a+o.a), up(s.b+o.b))
    __radd__ = __add__
    def __neg__(s): return I(-s.b, -s.a)
    def __sub__(s, o): o = I.of(o); return I(dn(s.a-o.b), up(s.b-o.a))
    def __rsub__(s, o): return I.of(o)-s
    def __mul__(s, o):
        o = I.of(o); c = (s.a*o.a, s.a*o.b, s.b*o.a, s.b*o.b)
        return I(dn(np.minimum(np.minimum(c[0], c[1]), np.minimum(c[2], c[3]))), up(np.maximum(np.maximum(c[0], c[1]), np.maximum(c[2], c[3]))))
    __rmul__ = __mul__
    def inv(s): return I(np.where((s.a > 0) | (s.b < 0), dn(1/s.b), np.nan), np.where((s.a > 0) | (s.b < 0), up(1/s.a), np.nan))
    def __truediv__(s, o): return s*I.of(o).inv()
    def sq(s): 
        lo = np.where(s.a > 0, s.a, np.where(s.b < 0, -s.b, 0.)); hi = np.maximum(np.abs(s.a), np.abs(s.b)); return I(np.maximum(dn(lo*lo), 0), up(hi*hi))
    def sqrt(s): return I(dn(np.sqrt(s.a)), up(np.sqrt(s.b)))
    def hull(s, o): return I(np.minimum(s.a, o.a), np.maximum(s.b, o.b))
    @staticmethod
    def of(o): return o if isinstance(o, I) else I(o)
def where(m, x, y): return I(np.where(m, x.a, y.a), np.where(m, x.b, y.b))
def testX(R, q, A, nmax=900):
    """+1: M(R,q) <= A (all coefficients positive), -1: M(R,q) >= A (all later coefficients negative), 0 undecided; also the number of sign changes of the coefficients (bound for the zeros).
    Ratios r_n = g_n/g_{n-1}: (n+1)^2 r_{n+1} = 2n^2 + (4p-2s)n - C - (n-1-s)^2/r_n is monotone in r_n, so intervals grow only by the true sensitivity."""
    R, q, A = I.of(R), I.of(q), I.of(A); p = q.sqrt(); s = R/p-1.; C = s+2.*(s*p)-q-A
    sh = np.broadcast(R.a, q.a, A.a).shape; res = np.zeros(sh, int); chg = np.zeros(sh, int); live = np.ones(sh, bool); sg = np.ones(sh)
    r = -C+I(np.zeros(sh)); neg = I(np.maximum(-s.b, 0.), np.maximum(-s.a, 0.)); crit = 4.*p-2.*s-2.*neg; c2 = C+2.*s.sq(); lin = 4.*p-2.*s
    for n in range(1, nmax):
        und = live & ~((r.a > 0) | (r.b < 0)); live = live & ~und                 # an undecided sign: give up (res = 0)
        flip = live & (r.b < 0); sg = np.where(flip, -sg, sg); chg += flip
        if n > 3:
            ok = live & (r.a >= up((n-1.)/n)) & (n-1 >= s.b) & ((crit*float(n)).a >= c2.b) & (crit.a > 0)
            res = np.where(ok & ((sg < 0) | (chg == 0)), sg, res); live = live & ~ok
        if not live.any(): break
        k = float(n); r = (2.*k*k+lin*k-C-(k-1.-s).sq()*r.inv())/((k+1.)**2)
    return res.astype(int), chg
def testY(q, A, nmax=500):
    """+1: N(q) <= A, -1: N(q) >= A, 0 undecided; sign changes bound the zeros in eta^2 in (0,1). Ratios r_k = c_k/c_{k-1}.
    With b_k = k|c_k|: b_{k-1} <= 2b_k and 2qk/(k-1) - A <= k(2k+1) reproduce themselves, b_k stays above a positive constant, the sum diverges at eta = 1"""
    q, A = I.of(q), I.of(A); sh = np.broadcast(q.a, A.a).shape
    r = A*.5+I(np.zeros(sh)); res = np.zeros(sh, int); chg = np.zeros(sh, int); live = np.ones(sh, bool); sg = np.ones(sh)
    for k in range(1, nmax):
        und = live & ~((r.a > 0) | (r.b < 0)); live = live & ~und
        flip = live & (r.b < 0); sg = np.where(flip, -sg, sg); chg += flip
        if k > 3:
            ok = live & (r.a >= up((k-1.)/(2.*k))) & ((2.*q*I(dn(k/(k-1.)), up(k/(k-1.)))-A).b <= k*(2.*k+1))
            res = np.where(ok & ((sg < 0) | (chg == 0)), sg, res); live = live & ~ok
        if not live.any(): break
        r = (2.*k*(2*k+1)+A-q*r.inv())/((2.*k+2)*(2*k+1))
    return res.astype(int), chg
# floating point guesses (no rigour needed): Newton on the backward continued fractions
def gN(q):
    q = np.asarray(q, float); p = np.sqrt(q); m = max(int(np.median(p)/2), 1)          # forward and backward ratios matched at the largest coefficient
    A = np.where(q > 9, q-2*p+1+.25/np.maximum(p, 1)+.25/np.maximum(q, 1), q*.33+q*q*.045)+np.where(q > 9, 1e-3, .3)
    for it in range(40):
        r = np.zeros_like(q); dr = np.zeros_like(q)
        for k in range(m+60, m-1, -1):
            D = 2*k*(2*k+1)+A-(2*k+2)*(2*k+1)*r; dD = 1-(2*k+2)*(2*k+1)*dr; r, dr = q/D, -q/D**2*dD
        u = A/2; du = .5*np.ones_like(q)
        for k in range(1, m): u, du = (2*k*(2*k+1)+A-q/u)/((2*k+2)*(2*k+1)), (1+q/u**2*du)/((2*k+2)*(2*k+1))
        d = (u-r)/(du-dr); A = A-d
        if np.max(np.abs(d)/(1+np.abs(A))) < 2e-15: break
    return A
def gM(R, q):
    p = np.sqrt(q); s = R/p-1; A = -q+2*s*p+s+s*s/(4*p+2)+.02
    for it in range(40):
        r = np.zeros_like(p); dr = np.zeros_like(p); C = s+2*s*p-q-A
        for n in range(int(60+60/np.min(p)), 0, -1):
            D = 2*n*n+(4*p-2*s)*n-C-(n+1)**2*r; dD = 1-(n+1)**2*dr; w = (n-1-s)**2; r, dr = w/D, -w/D**2*dD
        f = -C-r; d = f/(1-dr); A = A-d
        if np.max(np.abs(d)/(1+np.abs(A))) < 2e-15: break
    return A
def solve(R):
    q = np.where(R < 1.2, R*R*(1-.35*R/(R+.4)), R*R/4+R/2)
    for it in range(60):
        e = 1e-6*q; f = gM(R, q)+gN(q); g = gM(R, q+e)+gN(q+e); d = f*e/(g-f); q = np.maximum(q-d, q/3)
        if np.max(np.abs(d)/q) < 3e-14: break
    return q, (gN(q)-gM(R, q))/2
def enclose(R):
    q, A = solve(R); lo = np.full(len(R), np.nan); hi = lo.copy()
    for rel in (2e-13, 1e-12, 1e-11, 1e-10):
        todo = np.isnan(lo) | np.isnan(hi)
        if not todo.any(): break
        i = np.where(todo)[0]; d = np.maximum(rel*q[i], 1e-14); u, v, Au, Av = q[i]+d, q[i]-d, A[i]+d, A[i]-d
        ok1 = (testY(u, Au)[0] == 1) & (testX(R[i], u, -Au)[0] == 1); ok2 = (testY(v, Av)[0] == -1) & (testX(R[i], v, -Av)[0] == -1)
        hi[i] = np.where(ok1, u, np.nan); lo[i] = np.where(ok2, v, np.nan)
    return lo, hi
def grid(a, b, step):
    g = [a]
    while g[-1] < b: g.append(g[-1]+step(g[-1]))
    g.append(g[-1]+step(g[-1])); return np.array(g)
def part_grid(want, a, b, step):
    t0 = time.time(); g = grid(a, b, step); lo = np.empty(len(g)); hi = lo.copy()
    for i in range(0, len(g), 3000): lo[i:i+3000], hi[i:i+3000] = enclose(g[i:i+3000]); mem()
    for m in (40, 8, 1):                                                         # a block with very different R spoils the guesses: smaller blocks
        w = np.where(np.isnan(lo) | np.isnan(hi))[0]
        for i in range(0, len(w), m): lo[w[i:i+m]], hi[w[i:i+m]] = enclose(g[w[i:i+m]])
    nb = int((np.isnan(lo) | np.isnan(hi)).sum()); Q = lambda i, j: I(lo[i:j], hi[i:j]); r = lambda i, j: I(g[i:j]); n = len(g); w = []
    if want < 0:        # interval [r_k, r_k+1], slope from the left neighbour
        s = I((Q(1, n-1)-I(hi[0:n-2])).a)/(r(1, n-1)-r(0, n-2)); s = I(s.a)
        for j in (1, 2): e = j; x = r(e, n-2+e); w.append((4.*I(hi[e:n-2+e])-x-2.*x*s).b)
        m = np.maximum(*w); ok = bool((m < 0).all())
    else:
        s = (I(hi[2:n])-I(lo[1:n-1]))/(r(2, n)-r(1, n-1)); s = I(s.b); base = I(lo[1:n-1])
        for j in (0, 1): x = r(j, n-2+j); w.append((4.*(base-s*(r(1, n-1)-x))-x-2.*x*s).a)
        m = np.minimum(*w); ok = bool((m > 0).all())
    ok = ok and nb == 0
    print('RESULT B grid sign %+d on [%.6f, %.6f] points %d undecided %d smallest |bound| %.3e widest %.1e mem %.0f MB time %.1fs %s' % (want, g[1] if want < 0 else g[0], g[-1] if want < 0 else g[-2], n, nb, float(np.min(np.abs(m))), float(np.max(hi-lo)), mem(), time.time()-t0, 'OK' if ok else 'FAIL'), flush=True)
def encM(R, q, rel=3e-12):
    A = gM(R, q); d = rel*(1+np.abs(A)); a = testX(R, q, A+d)[0] == 1; b = testX(R, q, A-d)[0] == -1
    return I(np.where(b, A-d, np.nan), np.where(a, A+d, np.nan))
def encN(q, rel=1e-12):
    A = gN(q); d = rel*(1+np.abs(A)); a = testY(q, A+d)[0] == 1; b = testY(q, A-d)[0] == -1
    return I(np.where(b, A-d, np.nan), np.where(a, A+d, np.nan))
def part_mid(a, b, n):
    t0 = time.time(); g = np.linspace(a, b, n+1); h = 2.**-7; mn = 9.; bad = 0; mq = 0.
    for i in range(0, n, 2500):
        G = g[i:min(i+2500, n)+1]; lo, hi = enclose(G); Ra, Rb, qa, qb = G[:-1], G[1:], lo[:-1], hi[1:]
        R = I(Ra, Rb); q = I(qa, qb); o = lambda x: I(x)
        # monotone and convex: M up in R, down in q; difference quotients at the corners
        Mab = encM(Ra, qb)
        MR = I(((Mab-encM(Ra-h, qa))/(o(Ra)-o(Ra-h))).a, ((encM(Rb+h, qa)-encM(Rb, qb))/(o(Rb+h)-o(Rb))).b)
        Mq = I(((encM(Ra, qa)-encM(Rb, qa-h))/(o(qa)-o(qa-h))).a, ((encM(Rb, qb+h)-encM(Ra, qb))/(o(qb+h)-o(qb))).b)
        Nq = I(((encN(qa)-encN(qa-h))/(o(qa)-o(qa-h))).a, ((encN(qb+h)-encN(qb))/(o(qb+h)-o(qb))).b)
        x1 = MR*.5; x2 = -Mq; y2 = Nq; N = encN(qa).hull(encN(qb)); M = -N
        x3 = (6.*R*x2+(2.*q-2.*M)*x1-2.*R)/(4.*q); x4 = (10.*R*x3+(4.*q-4.*M+3.)*x2-6.*R*x1+2.*M-1.)/(6.*q)
        y4 = ((3.+4.*q+4.*N)*y2-1.-2.*N)/(6.*q); d = x2-y2; q1 = 2.*x1/d
        VX = 4.*x2-4.*q1*x3+q1.sq()*x4-(2.*x1-q1*x2).sq(); VY = y4-y2.sq()
        # second eigenvalues: at most one sign change of the coefficients at the lowered values
        gX, gY = 6.5, 5.5; c1 = testX(R, q, M-gX); c2 = testY(q, N-gY); good = (c1[1] <= 1) & (c1[0] == -1) & (c2[1] <= 1) & (c2[0] == -1)
        q2 = (2.*VX/gX+2.*q1.sq()*VY/gY)/d; dF = 2.*q1-1.-2.*R*q2
        bad += int((~good | ~(dF.a > 0)).sum()); mn = min(mn, float(np.nanmin(dF.a))); mq = max(mq, float(np.nanmax(q2.b))); mem()
    print("RESULT B mid F' > 0 on [%.6f, %.6f] boxes %d bad %d smallest bound %.4f largest q'' bound %.4f mem %.0f MB time %.1fs %s" % (a, b, n, bad, mn, mq, mem(), time.time()-t0, 'OK' if bad == 0 else 'FAIL'), flush=True)
def part_point(r):
    lo, hi = enclose(np.array([r])); R = I(np.array([r])); W = R.inv()-2.*I(lo, hi)/R.sq()
    print('RESULT B point R=%r W in [%.13f, %.13f] (last digit +/- 1) %s' % (r, float(W.a[0]), float(W.b[0]), 'OK' if W.b[0]-W.a[0] < 1e-10 else 'FAIL'))
RM = 1.997193                                                                    # floating point position of the minimum: only used to choose the grid
if __name__ == '__main__':
    m = sys.argv[1]
    if m == 'left': part_grid(-1, .40, 1.99717, lambda R: .02 if R < 1.7 else .1*(RM-R))
    if m == 'right':
        a, b = float(sys.argv[2]), float(sys.argv[3])
        part_grid(1, a, b, lambda R: .1*(R-RM) if R < 2.2 else .07*(R-RM) if R < 2.35 else .025 if R < 8 else .006 if R < 10 else .0022 if R < 12 else 1.9/R**3)
    if m == 'mid': part_mid(float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]))
    if m == 'point': part_point(float(sys.argv[2]))
