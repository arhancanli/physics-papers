# Program A, part 1 (paper, Sections 4 and 5): enclosures of q(R) and signs of F(R) = R^3 W'(R) = 4q - R - 2 R q'(R) on whole intervals.
# W = 1/R - 2 q/R^2, q = -R^2 E_el/2, convex in R. Both separated problems are tridiagonal matrices; the signs of the pivots are
# computed in ball arithmetic (python-flint). Floating point numbers are used only as guesses, which are then tested.
# Usage: a_grid.py left | a_grid.py right A B
import os, sys, time, math, resource
def mem():
    """peak memory in bytes; stops the program above MEMLIMIT_MB megabytes if that variable is set"""
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*(1 if sys.platform == 'darwin' else 1024)
    if m > 1e6*float(os.environ.get('MEMLIMIT_MB', 'inf')): print('RESULT stopped by the memory limit FAIL'); sys.exit(3)
    return m
import numpy as np
from flint import arb, ctx
ctx.prec = 90
LM = 90
AL2 = [arb((l+1)**2)/((2*l+1)*(2*l+3)) for l in range(2*LM+4)]          # a_l^2, eta P_l = a_l P_{l+1} + a_{l-1} P_{l-1}
DG = [AL2[2*k] + (AL2[2*k-1] if k > 0 else 0) for k in range(LM+1)]
OF2 = [AL2[2*k]*AL2[2*k+1] for k in range(LM+1)]                          # square of the off-diagonal element of eta^2
def union(lo, hi): return lo.union(hi)
def top_sign_N(A, q, p):
    """+1: A >= top eigenvalue proved; -1: A < top eigenvalue proved; 0: undecided. Even functions on [-1,1], matrix of L + q eta^2."""
    K = int(float(p.mid())) + 14
    lk = 2*K
    lo = A + lk*(lk+1) - q                      # A - tail block >= A + l(l+1) - q because eta^2 <= 1
    if not lo > 0: return 0
    s = union(lo, A + lk*(lk+1) - q*DG[K])
    q2 = q*q
    for k in range(K-1, -1, -1):
        s = A + 2*k*(2*k+1) - q*DG[k] - q2*OF2[k]/s
        if s < 0: return -1
        if not s > 0: return 0
    return 1
def top_sign_M(A, R, q, p, K):
    """same for the xi problem in Laguerre functions; p = sqrt(q) exact ball, sigma = R/p."""
    sg = R/p
    if not (sg < K and A > -q + 2*R - 2*p*(2*K+1)): raise ValueError('tail condition')
    d = lambda n: -q + 2*R - 2*p*(2*n+1) - arb((2*n+1)**2)/2 - arb(1)/2 + sg*(2*n+1)
    o = lambda n: (n+1)*(n+1-sg)
    s = union(o(K-1), A - d(K))                 # diagonal dominance of the tail
    if not s > 0: return 0
    for n in range(K-1, -1, -1):
        s = A - d(n) - o(n)**2/s
        if s < 0: return -1
        if not s > 0: return 0
    return 1
def fsolve(R):
    """floating point: p and A = N(q) for an array R, Newton on pivots, vectorised"""
    R = np.asarray(R, float); a2 = np.array([float(x.mid()) for x in AL2])
    dg = np.array([a2[2*k]+(a2[2*k-1] if k else 0) for k in range(LM+1)]); of = np.array([a2[2*k]*a2[2*k+1] for k in range(LM+1)])
    q = np.where(R < 1.2, R*R*(1-.35*R/(R+.4)), R*R/4+R/2); q = np.maximum(q, 1e-3)
    def N(q):                                   # top eigenvalue and derivative <eta^2>
        A = np.where(q > 9, q-2*np.sqrt(q)+1, q/3+.02*q*q)
        A = np.where(q > 9, A, q*.33+q*q*.045)
        A = np.maximum(A, 0)+1e-9+0*q; A = A+.5
        for it in range(60):
            s = A+2*LM*(2*LM+1)-q*dg[LM]; sA = np.ones_like(A); sq = -dg[LM]*np.ones_like(A)
            for k in range(LM-1, -1, -1):
                t = q*q*of[k]/s
                s1 = A+2*k*(2*k+1)-q*dg[k]-t
                sA1 = 1+t/s*sA; sq1 = -dg[k]-2*q*of[k]/s+t/s*sq
                s, sA, sq = s1, sA1, sq1
            dA = s/sA; A = A-dA
            if np.max(np.abs(dA)/(1+A)) < 1e-15: break
        return A, -sq/sA
    def M(R, q):
        p = np.sqrt(q); sg = R/p; Kf = 220
        A = -q+2*R-2*p-1+sg+.5*(1-sg)**2+.0+1.0/(1+p)
        for it in range(80):
            d = lambda n: -q+2*R-2*p*(2*n+1)-(2*n+1)**2/2-.5+sg*(2*n+1)
            dq = lambda n: -1-(2*n+1)/p-sg*(2*n+1)/(2*q)
            s = (A-d(Kf))*.75; sA = np.ones_like(A); sq = -dq(Kf)
            for n in range(Kf-1, -1, -1):
                o = (n+1)*(n+1-sg); oq = (n+1)*sg/(2*q)
                t = o*o/s
                s, sA, sq = A-d(n)-t, 1+t/s*sA, -dq(n)-2*o*oq/s+t/s*sq
            dA = s/sA; A = A-dA
            if np.max(np.abs(dA)/(1+np.abs(A))) < 1e-15: break
        return A, -sq/sA
    for it in range(40):
        n, nq = N(q); m, mq = M(R, q)
        dl = (n+m)/(nq+mq); q = np.maximum(q-dl, q/3)
        if np.max(np.abs(dl)/q) < 3e-15: break
    n, nq = N(q); m, mq = M(R, q)
    return q, (n-m)/2, np.abs(n+m)
def enclose(Rf, qf, Af, rel=4e-13, full=False):
    """returns qlo, qhi with qlo <= q(R) <= qhi proved, or None; full: also Alo <= N(qlo), N(qhi) <= Ahi"""
    R = arb(Rf); out = []; al = []
    dq = max(rel*qf, 1e-14)
    for sgn in (1, -1):
        q = arb(qf) + sgn*arb(dq); A = arb(Af) + sgn*arb(dq); p = q.sqrt()
        K = max(int(math.ceil(28/math.sqrt(qf))) + 8, 14)
        # q >= q(R)  <=>  M + N <= 0  : N <= A and M <= -A ;   q <= q(R): N >= A and M >= -A
        a = top_sign_N(A, q, p); b = top_sign_M(-A, R, q, p, K)
        if a != sgn or b != sgn: return None
        out.append(q); al.append(A)
    if full: return out[1].lower(), out[0].upper(), al[1].lower(), al[0].upper()
    return out[1].lower(), out[0].upper()
def make_enclosures(grid):
    q, A, res = fsolve(grid)
    enc = []; bad = 0
    for i in range(len(grid)):
        if i % 500 == 0: mem()
        e = None
        for rel in (4e-13, 4e-12, 4e-11, 4e-10):
            e = enclose(float(grid[i]), float(q[i]), float(A[i]), rel)
            if e: break
        if e is None: bad += 1
        enc.append(e)
    return enc, bad
def signs(grid, enc, want, lam=1):
    """signs of F = 4q - lam R - 2 R q' (lam = 1 is the ion; other values only in controls.py). want=-1: F<0 on every [r_k, r_{k+1}], k>=1; want=+1: F>0 on every [r_k,r_{k+1}], k<=n-3. returns list of failures and the smallest |F| bound"""
    fails = []; m = None; r = [arb(float(x)) for x in grid]; n = len(grid)
    rng = range(1, n-1) if want < 0 else range(0, n-2)
    for k in rng:
        if want < 0:
            s = (enc[k][0]-enc[k-1][1])/(r[k]-r[k-1])                    # <= q'(R), R >= r_k  (convexity)
            vals = [4*enc[j][1]-lam*r[j]-2*r[j]*s for j in (k, k+1)]    # chord above q, linear in R: end points
            ok = all(v < 0 for v in vals); w = max(float(v.upper()) for v in vals)
        else:
            s = (enc[k+2][1]-enc[k+1][0])/(r[k+2]-r[k+1])                # >= q'(R), R <= r_{k+1}
            vals = [4*(enc[k+1][0]-s*(r[k+1]-r[j]))-lam*r[j]-2*r[j]*s for j in (k, k+1)]
            ok = all(v > 0 for v in vals); w = min(float(v.lower()) for v in vals)
        if not ok: fails.append((float(grid[k]), w))
        q = abs(w); m = q if m is None else min(m, q)
    return fails, m
def grid_from(a, b, step):
    g = [a]
    while g[-1] < b: g.append(g[-1]+step(g[-1]))
    g += [g[-1]+step(g[-1]), g[-1]+2*step(g[-1])]
    return np.array([round(x*2**40)/2**40 for x in g])
if __name__ == "__main__":
    t0 = time.time(); mode = sys.argv[1]
    if mode == 'left':
        g = grid_from(.40, 1.9, lambda R: .03 if R < 1.6 else .12*(1.99-R)); want = -1
    elif mode == 'right':
        a, b = float(sys.argv[2]), float(sys.argv[3]); want = 1
        def st(R):
            if R < 3: return .10*(R-1.99)
            if R < 8: return .03
            if R < 10: return .008
            if R < 12: return .003
            return 1.7/R**3
        g = grid_from(a, b, st)
    enc, bad = [], 0; ch = 4000
    for i in range(0, len(g), ch):
        e, bd = make_enclosures(g[i:i+ch]); enc += e; bad += bd
    if bad: print('RESULT A', mode, 'not certified points', bad, 'FAIL', [float(g[i]) for i in range(len(g)) if enc[i] is None][:5]); sys.exit(1)
    f, m = signs(g, enc, want)
    lo, hi = (g[1], g[-1]) if want < 0 else (g[0], g[-2])
    print('RESULT A %s sign %+d on [%.6f, %.6f] points %d failures %d smallest |bound| %.3e widest q %.1e time %.1fs mem %.0f MB %s' % (mode, want, lo, hi, len(g), len(f), m, max(float((e[1]-e[0]).upper()) for e in enc), time.time()-t0, mem()/1e6, 'OK' if not f else 'FAIL '+str(f[:3])))
