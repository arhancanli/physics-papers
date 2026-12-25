# Program A, part 2 (paper, Section 6): F'(R) = 2q' - 1 - 2R q'' > 0 on boxes covering [a, b], and the signs of F at 1.997192 and 1.997194.
# q'' <= [2 Var_X(2xi - q' xi^2)/gX + 2 q'^2 Var_Y(eta^2)/gY]/d, moments from the eigenvectors with bounds for the tails.
# Usage: a_middle.py 1.92 2.11 760
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, time
from a_grid import *
def pivots_X(A, R, q, p, K, count=False):   # count: every pivot must have a proved sign (else only the pivot 0 may be undecided)
    sg = R/p
    if not (sg < K and A > -q + 2*R - 2*p*(2*K+1)): raise ValueError('tail')
    d = lambda n: -q + 2*R - 2*p*(2*n+1) - arb((2*n+1)**2)/2 - arb(1)/2 + sg*(2*n+1)
    o = [(n+1)*(n+1-sg) for n in range(K+1)]
    s = [None]*(K+1); s[K] = union(o[K-1], A-d(K)); c = 0
    for n in range(K-1, -1, -1):
        s[n] = A - d(n) - o[n]**2/s[n+1]
        if s[n] < 0: c += 1
        elif not s[n] > 0 and (n > 0 or count): raise ValueError('pivot undecided %d' % n)
    return s, o, c
def pivots_Y(A, q, p, K, count=False):
    lk = 2*K; lo = A + lk*(lk+1) - q
    if not lo > 0: raise ValueError('tail Y')
    s = [None]*(K+1); s[K] = union(lo, A+lk*(lk+1)-q*DG[K]); c = 0
    for k in range(K-1, -1, -1):
        s[k] = A + 2*k*(2*k+1) - q*DG[k] - q*q*OF2[k]/s[k+1]
        if s[k] < 0: c += 1
        elif not s[k] > 0 and (k > 0 or count): raise ValueError('pivot Y undecided')
    return s, c
def box(Ra, Rb, ea, eb, Aa, Ab, gX, gY):
    R = arb(Ra).union(arb(Rb)); q = ea[0].union(eb[1]); A = Aa.union(Ab); p = q.sqrt()      # q and N(q) increase with R
    K = 60
    s, o, c0 = pivots_X(-A, R, q, p, K)
    if c0: raise ValueError('negative pivot X')          # so s_n > 0 for n >= 1; s_0 contains 0, because A contains -M
    x = [arb(1)]
    for n in range(K): x.append(x[-1]*o[n]/s[n+1])
    # tail: x_{n+1}/x_n <= o_n/(o_n + c_n), c_n = -A + q - 2R + 2p(2n+3) >= 5 (n+1) for n >= K-3 is checked, o_n <= (n+1)^2
    n0 = K-3
    assert -A + q - 2*R + 2*p*(2*n0+3) > 5*(n0+1) and 4*p > 5
    # x_n <= x_{n0} ((n0+5)/(n+1))^5 for n >= n0
    xn0 = x[n0]
    ap = lambda v, m: [(2*n+1)*v[n] - (n*v[n-1] if n else 0) - (n+1)*v[n+1] for n in range(m)]
    y1 = ap(x, K); y2 = ap(y1, K-1)
    # tail sums over n >= K-1: |x_n| <= t_n, |(x X)_n| <= (4n+2) t_{n-1}, |(x^2 X)_n| <= (4n+2)(4n+6) t_{n-2} <= 24 n^2 t_{n-2}
    def tl(pw, cst):                             # sum_{n>=K-1} cst (n+1)^pw t_{n-2}^2,  t_{n-2} <= xn0 ((n0+5)/(n-1))^5, n+1 <= 1.04 (n-1)
        N1 = arb(K-2); return cst*arb('1.04')**pw*xn0**2*arb(n0+5)**10*(N1**(pw-10) + N1**(pw-9)/(9-pw))
    sq = lambda v, w, m: sum((v[n]*w[n] for n in range(m)), arb(0))
    m = K-1; z = arb(0)
    def tot(v, w, pw, cst):
        t = tl(pw, cst).upper(); return sq(v, w, m) + (-arb(t)).union(arb(t))
    n00 = tot(x, x, 0, 1); n01 = tot(x, y1, 1, 4); n11 = tot(y1, y1, 2, 16); n12 = tot(y1, y2, 3, 96); n22 = tot(y2, y2, 4, 576)
    a1, a2, a3, a4 = n01/n00, n11/n00, n12/n00, n22/n00                                      # moments of x = 2p(xi-1)
    h = 1/(2*p); X1 = 1+a1*h; X2 = 1+2*a1*h+a2*h**2; X3 = 1+3*a1*h+3*a2*h**2+a3*h**3; X4 = 1+4*a1*h+6*a2*h**2+4*a3*h**3+a4*h**4
    Ky = 16; sy, c0 = pivots_Y(A, q, p, Ky); y = [arb(1)]; oy = [OF2[k].sqrt() for k in range(Ky+1)]
    if c0: raise ValueError('negative pivot Y')
    for k in range(Ky): y.append(y[-1]*q*oy[k]/sy[k+1])
    assert q*oy[Ky]/(A+2*(Ky)*(2*Ky+1)-q) < 0.25 and all(q*oy[k]/sy[k+1] < 0.25 for k in range(Ky-4, Ky))
    w = [DG[k]*y[k] + oy[k]*y[k+1] + (oy[k-1]*y[k-1] if k else 0) for k in range(Ky)]
    t = (4*y[Ky-1]**2).upper(); T = (-arb(t)).union(arb(t))                                   # |eta^2 Y| tail <= norm of the tail from Ky-1
    m0 = sum((v*v for v in y[:Ky]), arb(0))+T; Y2 = (sum((y[k]*w[k] for k in range(Ky)), arb(0))+T)/m0; Y4 = (sum((v*v for v in w), arb(0))+T)/m0
    d = X2 - Y2; q1 = 2*X1/d
    varX = 4*X2 - 4*q1*X3 + q1**2*X4 - (2*X1 - q1*X2)**2; varY = Y4 - Y2**2
    _, _, c = pivots_X(-A-gX, R, q, p, K, True); _, cy = pivots_Y(A-gY, q, p, Ky, True)
    if c != 1 or cy != 1: raise ValueError('gap %d %d' % (c, cy))
    q2 = (2*varX/gX + 2*q1**2*varY/gY)/d
    return 4*q - R - 4*R*X1/d, 2*q1 - 1 - 2*R*q2, q2, q1
if __name__ == "__main__":
    a, b, n = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]); t0 = time.time()
    g = np.round(np.linspace(a, b, n+1)*2**30)/2**30; qf, Af, _ = fsolve(g)
    e = [enclose(float(g[i]), float(qf[i]), float(Af[i]), full=True) for i in range(n+1)]
    if None in e: print('RESULT A mid FAIL enclosure'); sys.exit(1)
    ok = True; mn = None; mq2 = None
    for i in range(n):
        F, dF, q2, q1 = box(float(g[i]), float(g[i+1]), e[i], e[i+1], e[i][2], e[i+1][3], arb('6.6'), arb('5.6'))
        l = dF.lower(); ok = ok and l > 0; mn = l if mn is None else min(mn, l, key=float); mq2 = max(mq2 or 0, float(q2.upper()))
    print('RESULT A mid F\' > 0 on [%.6f, %.6f] boxes %d smallest bound %.4f largest bound of q\'\' %.4f mem %.0f MB time %.1fs %s' % (g[0], g[-1], n, float(mn), mq2, mem()/1e6, time.time()-t0, 'OK' if ok else 'FAIL'))
    # the minimum: signs of F at two points through F = 4q - R - 4R<xi>/d, and the energy
    for r in (1.997192, 1.997194) if n > 100 else ():
        qq, AA, _ = fsolve([r]); en = enclose(r, float(qq[0]), float(AA[0]), full=True)
        F, _, _, _ = box(r, r, en, en, en[2], en[3], arb('6.6'), arb('5.6')); W = 1/arb(r)-2*en[0].union(en[1])/arb(r)**2
        print('RESULT A point R=%r sign of F %s F in %s W in %s' % (r, '-1' if F < 0 else '+1' if F > 0 else 'FAIL', F.str(8), W.str(14)))
