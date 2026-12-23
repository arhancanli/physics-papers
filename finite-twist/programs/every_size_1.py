# every_size_1.py: the lattice sums in Step 4 of Section 8 (Theorem 2.4: every even L >= 2, |phi| <= pi, T = 0).
# Certifies  (lambda/theta^2)*[bracket of Proposition 8.1] >= c - C v,  v = L/(V|phi|),  for all v < c/C; for v >= c/C the theorem only says E(phi) >= E(0).
# Usage: python every_size_1.py          the two cases of the theorem, a control that must be refused, and two floating point values
#        python every_size_1.py d c C    one case
# Error model: every operation in IEEE double has a relative error <= 2^-53. The tables of 4 sin^2 come from Arb balls and are moved outward by 2 ulp.
# Every sum has at most 2e7 terms >= 0, each made with fewer than 40 operations whose intermediate values are below 50 times the result; for E > 2d the
# lower bound of E is on the wrong side, but 4d-E >= 2e-6 there, which costs a relative error below 2e-9 of single terms next to Q. MARG covers all of this.
import sys, time, resource
import numpy as np
from flint import arb, ctx
ctx.prec = 80
MARG = 5e-9
pi = np.pi
UP = lambda x: np.nextafter(np.nextafter(x, np.inf), np.inf)
DN = lambda x: np.nextafter(np.nextafter(x, -np.inf), -np.inf)
def lo(b): return float(DN(float(b.lower())))
def hi(b): return float(UP(float(b.upper())))
def peak(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (2**20 if sys.platform == 'darwin' else 2**10)

def e_tab(L):
    """lower bounds of 2-2cos(2 pi k/L), k = 0..L/2"""
    out = np.array([lo(4 * ((arb(k) / L).sin_pi())**2) for k in range(L // 2 + 1)]); out[0] = 0.; return out
def a(l, b):
    """a(l) = ((1-beta l)^+)^2/l"""
    t = np.maximum(1 - b * l, 0); return t * t / l
def Bfun(E, d, b):
    """B = (a(E)+a(4d-E))^(1/2), decreasing in E for E <= 2d and symmetric about 2d"""
    E = np.minimum(E, 4 * d - E); return np.sqrt(a(E, b) + a(4 * d - E, b))
def mean_B(L, d, b):
    """upper bound of V^-1 sum over q != 0,Q of B_q"""
    e = e_tab(L); n = L // 2; wt = np.full(n + 1, 2.); wt[0] = wt[n] = 1.; tot = 0.
    if d == 2:
        for s in range(0, n + 1, 256):
            E = e[s:s + 256, None] + e[None, :]
            if s == 0: E[0, 0] = 4.
            if s + 256 > n: E[n - s, n] = 4.
            B = Bfun(E, 2, b)
            if s == 0: B[0, 0] = 0.
            if s + 256 > n: B[n - s, n] = 0.
            tot += float(wt[s:s + 256] @ (B @ wt))
    else:
        i, j = np.triu_indices(n + 1); e2 = e[i] + e[j]; w2 = wt[i] * wt[j] * np.where(i == j, 1., 2.)
        for k in range(n + 1):
            E = e[k] + e2; z = None
            if k == 0: E[0] = 6.; z = 0
            if k == n: E[-1] = 6.; z = -1
            B = Bfun(E, 3, b)
            if z is not None: B[z] = 0.
            tot += wt[k] * float(w2 @ B)
    return tot / L**d * (1 + MARG)
def int_B(N, d, b):
    """upper bound of the integral of B dq/(2 pi)^d: value at the lower corner of every cell of side pi/N in E <= 2d, twice; in the cell at 0 the bound pi/(2|q|) is integrated"""
    e = np.array([lo(4 * (((arb(k) / N) / 2).sin_pi())**2) for k in range(N + 1)]); e[0] = 0.; tot = 0.; h = pi / N
    if d == 2:                                  # E <= 4 is q1+q2 <= pi: cells i+j <= N-1, those with i+j = N-1 are cut in half
        for i in range(N):
            E = e[i] + e[:N - i]
            if i == 0: E[0] = 1.
            B = Bfun(np.minimum(E, 4.), 2, b)
            if i == 0: B[0] = 0.
            tot += float(B.sum()) - 0.5 * float(B[-1])
        corner = 2 * np.arcsinh(1.) * h * (pi / 2) + h * h * np.sqrt(float(np.max(a(np.array([4 * d - 0.1, 4. * d]), b))) + 1e-9)
        return 2 * (tot * h * h + corner) / pi**2 * (1 + MARG)
    i, j = np.triu_indices(N); e2 = e[i] + e[j]; w2 = np.where(i == j, 1., 2.); o = np.argsort(e2, kind='stable'); e2 = e2[o]; w2 = w2[o]
    for k in range(N):
        m = np.searchsorted(e2, 6. - e[k], side='right')
        if m == 0: continue
        E = e[k] + e2[:m]
        if k == 0: E[0] = 1.
        B = Bfun(np.minimum(E, 6.), 3, b)
        if k == 0: B[0] = 0.
        tot += float(w2[:m] @ B)
    corner = (pi / 2) * h * h * 1.2 + h**3      # the integral of 1/|q| over the cube [0,h]^3 is below 1.2 h^2
    return 2 * (tot * h**3 + corner) / pi**3 * (1 + MARG)
def axes(L, d, b, N=2000):
    """upper bound of the part of V^-1 sum B_q that the cells do not cover: momenta with a component 0 and their images q+Q, with B <= E^(-1/2)"""
    s = 0.5 * (1 / np.sin(pi / L) + (L / pi) * np.log(1 / np.tan(pi / (2 * L))))     # >= sum over k = 1..L/2 of 1/(2 sin(pi k/L))
    if d == 2: return 8 * s / L**2 * (1 + MARG)
    e = np.array([4 * np.sin(pi * k / (2 * N))**2 for k in range(N + 1)]); E = e[:N, None] + e[None, :N]; E[0, 0] = 1.; T = 1 / np.sqrt(E); T[0, 0] = 0.; h = pi / N
    J = (T.sum() * h * h + 2 * np.arcsinh(1.) * h * pi / 2) / pi**2
    return 6 * (J / L + 4 * s / L**3) * (1 + MARG)

def certify(d, c, C):
    b = {2: .158, 3: .085}[d]; t0 = time.time(); ok_all = [True]; worst = (-9,)
    L1, L0, k0, k1, Nint = {2: (200, 4000, 12, 50, 16000), 3: (60, 600, 6, 15, 1200)}[d]
    def say(name, ok, *x):
        ok_all[0] &= bool(ok); print('  CERTIFIED' if ok else '  REFUSED  ', name, *x, flush=True)
    def lam_hi(phi, L): return 4 * np.sin(phi / (2 * L))**2 * (1 + 1e-13)
    def bracket(Y, phib, L):                    # lower bound of (E(phi)-E(0))/(V theta^2) on a cell with right end phib, if positive
        ka = b * lam_hi(phib, L); o = np.sqrt(1 - ka) * (1 - 1e-15); th = phib / L
        br = .5 * (1 - (1 - o)**2 / (2 * o)) - d * b - Y * Y / (2 * b * o * o * (1 + o)**2)
        return np.where(br > 0, br * (1 - th * th / 12), br) - 1e-12
    def Kl(phib, L): o = np.sqrt(1 - b * lam_hi(phib, L)); return o * (1 + o)**2 / 4 * (1 - 1e-13)
    rho = lambda y: 2 / (1 + np.sqrt(1 - np.minimum(y * (1 + 1e-12), 1))) - 1
    print('case d=%d c=%g C=%g beta=%g' % (d, c, C, b))
    say('1/(2d) - 4 beta + 4 d beta^2 <= 0, so B <= E^(-1/2)', 1 / (2 * d) - 4 * b + 4 * d * b * b <= 0)
    # first group: every L < L1 with all momenta; 48 cells in phi
    def Y_all(L, pa, pb):
        n = L // 2; et = e_tab(L); wt = np.full(n + 1, 2.); wt[0] = wt[n] = 1.
        def s2(p): return np.array([lo(4 * (((arb(k) + arb(p) / (2 * arb.pi())) / L).sin_pi())**2) for k in range(L)])
        e1 = np.minimum(s2(pa), s2(pb)); lb = lam_hi(pb, L); K = Kl(pb, L)
        l = e1[(slice(None),) + (None,) * (d - 1)] + (et[None, :] if d == 2 else et[None, :, None] + et[None, None, :])
        l = np.maximum(l, 4 * np.sin(pa / (2 * L))**2 * (1 - 1e-13)); m = np.maximum(1 - b * l * (1 - 1e-14), 0) * (1 + 1e-14)
        r = m * m / l * (1 + rho(lb * m / (K * l)))**2; r = (r + np.roll(r[::-1], 1, axis=0)) / 2
        q = np.roll(r, n, axis=0); q = q[:, ::-1] if d == 2 else q[:, ::-1, ::-1]; g = np.sqrt((r + q) / 2)
        return float((g @ wt).sum() if d == 2 else ((g @ wt) @ wt).sum()) / L**d * (1 + MARG)
    lst = []
    for L in range(2, L1, 2):
        pm = C * L / (L**d * c)
        if pm >= pi: lst.append('%d:v>=c/C' % L); continue
        edge = np.exp(np.linspace(np.log(pm), np.log(pi * (1 + 1e-12)), 49)); need = -9
        for pa, pb in zip(edge[:-1], edge[1:]):
            br = float(bracket(Y_all(L, pa, pb), pb, L)); need = max(need, (c - br) * L**d * pb / L)
        lst.append('%d:%.3f' % (L, need)); worst = max(worst, (need, L))
    print('   needed C for L:', ' '.join(lst) if len(lst) < 40 else ' '.join(lst[:2] + ['...'] + lst[17:24] + ['...'] + lst[-3:]))
    say('all even 2<=L<%d one by one, all momenta:' % L1, worst[0] <= C, '%d sizes, largest needed C %.4f at L=%d' % (len(lst), *worst), '%.0fs %.0f MB' % (time.time() - t0, peak()))
    # second and third group, L >= L1: Y <= mean(B)/sqrt2 + 2 sqrt2 v (1+..) + rest
    pe = np.linspace(0, pi * (1 + 1e-12), 17)
    def shell(i, z):                            # all k in Z^d with i < |k|_inf <= z
        r = np.arange(-z, z + 1); g = np.meshgrid(*([r] * d), indexing='ij'); m = np.max(np.abs(g), axis=0) > i; return [x[m].astype(float) for x in g]
    def lhat(kk, p):                            # L1^2 l at L1; L^2 l increases with L
        s = (2 * L1 * np.sin(np.abs(2 * pi * kk[0] + p) / (2 * L1)))**2
        for x in kk[1:]: s = s + (2 * L1 * np.sin(np.abs(2 * pi * x) / (2 * L1)))**2
        return s * (1 - 1e-12)
    near = shell(0, k0); far = shell(k0, k1); NR = []; TL = []
    for pa, pb in zip(pe[:-1], pe[1:]):
        K = Kl(pb, L1); ab = np.sqrt(sum(x * x for x in near)) * 2 * pi; G = 0
        for sg in (1, -1):
            lh = np.minimum(lhat(near, sg * pa), lhat(near, sg * pb)); G = G + (1 + rho(pb * pb / (K * lh)))**2 / lh / 2
        lm = ((ab + pb) / L1)**2; aQ = np.maximum(1 - b * (4 * d - lm), 0)**2 / (4 * d - lm)
        A = np.sqrt(G / 2 + aQ * 1.02 / 2 / L1**2)
        NR.append(float((A - 1 / (np.sqrt(2) * ab) + b * ab / (np.sqrt(2) * L1**2)).sum() + 1e-9 * len(ab)))
        r = np.sqrt(lhat(far, 0.)); u = pb / r; q = 2 * pi * np.sqrt(sum(x * x for x in far)) / L1; rr = rho(pb * pb / (K * (r - pb)**2)); E = np.minimum(q * q, 2 * d)
        S = float(((1 + rr) * pb * pb * (2 + u)**2 / ((1 - u)**6 * 2 * np.sqrt(2) * (1 - b * E) * r**3) + rr / (np.sqrt(2) * r)).sum()) * (1 + 1e-9)
        u = pb / (4 * (k1 + 1)); y = pb * pb / (K * (4 * (k1 + 1) - pb)**2); r0 = float(rho(y))
        cf = pb * pb * ((1 + r0) * (2 + u)**2 / ((1 - u)**6 * 2 * np.sqrt(2) * (1 - 2 * d * b)) + 1 / (K * (1 - u)**2 * np.sqrt(2) * (1 + np.sqrt(1 - y))**2))
        u1 = pb / (2 * L1); ec = pb * pb * (1 / 8 + (2 + u1)**2 / (16 * (1 - u1)**6)) * (1 + r0) * np.sqrt(2 * d) / (2 * np.sqrt(2) * (1 - 2 * d * b))
        TL.append((S, float(cf), float(ec)))
    NR = np.array(NR); S, cf, ec = np.array(TL).T
    def rest(L):
        beyond = 8 / 64 / k1 if d == 2 else (24 / 64) * np.log(L / (2 * k1)) + 2 / 64 / (2 * k1**2)
        return (2 * L / L**d) * (np.maximum(NR, 0) + S + cf * beyond) + ec / L**2
    def check(m, Ll, Lr):                       # all L in [Ll,Lr] with mean of B <= m; the bracket is concave in Y, so the ends of an interval of v suffice
        Y0 = m / np.sqrt(2) + rest(Ll); vmax = c / C; bad = -9; va = Lr / Lr**d / pe[1:]
        vb = np.minimum(np.where(pe[:-1] > 0, Ll / Ll**d / np.maximum(pe[:-1], 1e-300), vmax), vmax); act = va < vmax
        for v in (va, vb):
            br = bracket(Y0 + 2 * np.sqrt(2) * v * (1 + pi**2 / (20 * Ll**2)), pe[1:], Ll); bad = max(bad, float(np.max(np.where(act, c - C * v - br, -9))))
        return bad
    w = (-9,)
    for L in range(L1, L0, 2): w = max(w, (check(mean_B(L, d, b), L, L), L))
    say('all even %d<=L<%d one by one, exact mean of B:' % (L1, L0), w[0] <= 0, 'largest defect %.5f at L=%d' % w, '%.0fs %.0f MB' % (time.time() - t0, peak()))
    I = int_B(Nint, d, b); w = (-9,); L = L0
    while L < 1e9: w = max(w, (check(I + axes(L, d, b), L, 2 * L), L)); L *= 2
    w = max(w, (max(float(c - C * v - bracket(I / np.sqrt(2) + 1e-6 + 2 * np.sqrt(2) * v, pi, 1e9)) for v in (0, c / C)), 10**9))
    say('all even L>=%d at once, integral of B <= %.5f:' % (L0, I), w[0] <= 0, 'largest defect %.5f at block from L=%d' % w)
    print('CASE', 'ALL OK' if ok_all[0] else 'REFUSED', 'd=%d c=%g C=%g beta=%g' % (d, c, C, b), '%.0fs peak %.0f MB' % (time.time() - t0, peak()), flush=True)
    return ok_all[0]

def limit(d):
    """floating point, no bound: midpoint rule with one extrapolation (error of order h^(d-1) from the points 0 and Q); limit of the bracket for L -> infinity, then v -> 0"""
    b = {2: .158, 3: .085}[d]
    def mid(n):
        e = 4 * np.sin(pi * (np.arange(n) + .5) / (2 * n))**2; E = e[:, None] + e[None, :]
        return float(np.mean(Bfun(E, 2, b)) if d == 2 else np.mean([np.mean(Bfun(E + x, 3, b)) for x in e]))
    n = 1500 if d == 2 else 120; f = 2**(d - 1); I = (f * mid(2 * n) - mid(n)) / (f - 1)
    print('floating point d=%d: integral of B %.5f, limit of the bracket %.4f' % (d, I, .5 - d * b - I * I / 2 / (8 * b)))

if len(sys.argv) > 3: sys.exit(0 if certify(int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3])) else 1)
good = certify(2, .018, 2.2) & certify(3, .1, 4.)
print('control, must be refused:'); good &= not certify(3, .12, 4.)
limit(2); limit(3)
print('RESULT every_size_1', good); sys.exit(0 if good else 1)
