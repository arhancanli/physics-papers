"""Program B for Proposition 4.6: the same inequality on the same boxes, in exact integer arithmetic with directed rounding.
   python bosons_integer.py boxes.txt [control]
Numbers are integers in units of 2^-40, rounded in the safe direction.  pi and the cosines come from integer Taylor sums with a
stated remainder.  Different from program A: no floating point, momenta grouped by the two sums of cell data, S taken from the
dual formula S = max_a (a f - K a^2 (a+delta)), K = kappa w/M, evaluated as a supporting line at a rational point."""
import sys, math
from fractions import Fraction as Q
B = 40; ONE = 1 << B
fl = lambda x: math.floor(Q(x) * ONE); ce = lambda x: math.ceil(Q(x) * ONE)
def atan_inv(n):                        # arctan(1/n) enclosed, rational
    s, k = Q(0), 0
    while Q(1, (2 * k + 1) * n ** (2 * k + 1)) > Q(1, 1 << 60): s += Q((-1) ** k, (2 * k + 1) * n ** (2 * k + 1)); k += 1
    e = Q(1, (2 * k + 1) * n ** (2 * k + 1)); return s - e, s + e
a5, a239 = atan_inv(5), atan_inv(239); PIlo, PIhi = 16 * a5[0] - 4 * a239[1], 16 * a5[1] - 4 * a239[0]
def cos_iv(x):                          # rational x in [0, 3.2]: enclosure of cos x
    t, s, k = Q(1), Q(1), 0; x = Q(round(x * (1 << 60)), 1 << 60)
    while k < 20 or abs(t) > Q(1, 1 << 60): k += 1; t = Q(math.floor(-t * x * x / ((2 * k - 1) * 2 * k) * (1 << 80)), 1 << 80); s += t
    return s - Q(1, 1 << 50), s + Q(1, 1 << 50)          # remainder < 2^-60, roundings < 40*2^-80*10^2, argument 2^-60
def cu(n, d): return -(-n // d)         # ceiling division
def read(fn): return [tuple(Q(t) for t in l.split()) for l in open(fn) if l.strip() and l[0] != "#"]
def covers(boxes):                      # every corner cell of the common refinement lies in some box (independent of program A)
    X = sorted({b[i] for b in boxes for i in (0, 1)}); assert X[0] == Q(1, 100) and X[-1] == Q(1, 2)
    for a, b in zip(X, X[1:]):
        col = [q for q in boxes if q[0] <= a and q[1] >= b]; Y = sorted({q[i] for q in col for i in (2, 3)}); assert Y[0] == 0 and Y[-1] == 1
        assert all(any(q[2] <= c and q[3] >= d for q in col) for c, d in zip(Y, Y[1:]))
tab = {}
def cell_data(lam, n):                  # P with cos P <= 1-3/lam (or P = pi), integer enclosures of cos and lower bounds of sin^2 per interval
    full = lam <= Q(3, 2)
    if full: P = PIhi
    else:
        P = Q(math.ceil(math.acos(float(1 - 3 / lam)) * (1 << 30)) + 2, 1 << 30)
        if P > PIlo: full, P = True, PIhi
        else: assert cos_iv(P)[1] <= 1 - 3 / lam
    if (P, n) not in tab:
        c = [cos_iv(P * i / n) for i in range(n + 1)]; s2 = [max(Q(0), 1 - max(x[0] ** 2, x[1] ** 2)) for x in c]; s2[0] = Q(0)
        if full: s2[n] = Q(0); c[n] = (Q(-1), Q(-1) + Q(1, 1 << 48))
        tab[P, n] = [ce(x[1]) for x in c], [fl(x[0]) for x in c], [fl(min(s2[i], s2[i + 1])) for i in range(n)]
    return (P,) + tab[P, n]
def integral(r0, r1, y1, lam, kap, n):  # upper bound, a rational number
    P, chi, clo, w = cell_data(lam, n); h = P / n; d = fl(max(Q(0), 1 - 2 * r1)); t = r0 * (1 - y1); m0 = 1 - 2 * t * (1 - t); b = max(1 - 4 * r1, -m0)
    M0, Bn, L, Kn = ce(6 * m0), 6 * b, ce(lam), kap; bn = fl(abs(Bn)); neg = Bn < 0; tot = 0; sing = Q(0); kq = fl(kap); th = 3 * ONE
    fbase = ONE - fl(lam); lam3 = ce(lam / 3)
    for i in range(n):
        for j in range(i, n):
            cij, wij, dij = chi[i] + chi[j], w[i] + w[j], clo[i + 1] + clo[j + 1]
            for k in range(j, n):
                sh = cij + chi[k]; f = fbase + ((lam3 * sh >> B) + 1 if sh >= 0 else 0)       # f = 1-lam+lam*gamma, rounded up; negative gamma gives f <= 0
                if f <= 0: break
                mu = 1 if i == k else 3 if i == j or j == k else 6
                if neg: M = M0 + (cu(ce(-Bn / 3) * sh, ONE) if sh > 0 else 0)
                else: sl = dij + clo[k + 1]; g3 = fl(Bn / 3) if sl >= 0 else ce(Bn / 3); M = M0 - (g3 * sl >> B)
                W = wij + w[k]
                if W < 16:              # cell touching a zero of w: int 1/|q| over a cube of side h is at most 1.21 h^2; h/sin h <= 1/(1-h^2/6)
                    fq = Q(f, ONE); v = fq ** 3 * Q(M, ONE) / (3 * kap); sing += mu * Q(math.isqrt(math.ceil(v * (1 << 80))) + 1, 1 << 40) * Q(2, 3) * Q(121, 100) * h * h / (1 - h * h / 6); continue
                K = kq * W // M         # lower bound of kappa w/M
                # K a^3 + K d a^2 is convex in a >= 0: at any a, the maximum of a f - K a^2(a+d) over a' is at most  a f' ... use the stationary point with outward error
                if K == 0: raise ZeroDivisionError
                z = cu(f * ONE, K); a = (math.isqrt(d * d + 3 * z * ONE) + 1 - d) // 3 + 1    # upper bound of the maximiser: a = (-d+sqrt(d^2+3z))/3
                tot += mu * cu(f * a * (2 * a + d), (3 * a + 2 * d) * ONE)                     # increasing in a: d/da[a(2a+d)/(3a+2d)] > 0
    return (Q(tot, ONE) * h ** 3 + sing) / PIlo ** 3
def F(b):
    r0, r1, y0, y1, lam, kap, n = b; assert lam >= 1 and kap > 0 and 4 * lam >= 3 * kap; k = Q(3, 4) * kap
    q = lambda r: (1 - k) * r - (lam - k) * r * r * (1 - y0 * y0)
    return min(q(r0), q(r1)) - integral(r0, r1, y1, lam, kap, int(n))
if __name__ == "__main__":
    BX = read(sys.argv[1]); covers(BX)
    if len(sys.argv) > 2: BX = [b[:5] + (b[5] / 4, b[6]) for b in BX]           # control: wrong multipliers
    worst = None
    for b in BX:
        v = F(b) / b[1]; worst = min(worst or (v, b), (v, b))
        if v < Q(1, 100): print("REFUSED box", *b, "bound %.5f" % v); sys.exit(1)
    print("boxes %d: smallest lower bound of F/rho = %.5f at rho in [%s,%s], y in [%s,%s]" % (len(BX), worst[0], *worst[1][:4]))
    print("CERT F >= rho/100 on [1/100,1/2] x [0,1]"); print("RESULT B OK")
