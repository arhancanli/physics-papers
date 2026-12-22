"""Program A for Proposition 4.6 (bosons on the cubic lattice, 1/100 <= rho <= 1/2).
   python bosons_float.py find boxes.txt     search for multipliers and write the table of boxes (not part of the proof)
   python bosons_float.py check boxes.txt [control]     prove the inequality on every box of the table
Each box is rho in [r0,r1], y in [y0,y1], with multipliers lam >= 1, kap > 0.  The integral over (0,pi)^3 is bounded by an upper sum over
the cells of a uniform grid: every factor is replaced by its largest value in the cell.  Double precision; all terms are positive,
and the sum is multiplied by 1+1e-9, far above the rounding error of about 1e6 additions and 20 operations per term (below 1e-12)."""
import sys, numpy as np
from fractions import Fraction as Q
PI = np.pi
def cells(P, n, full, mid=False):                     # mid=True: midpoint values, used only by the search
    e = P * np.arange(n + 1) / n; c = np.cos(e); s2 = np.sin(e) ** 2
    if full: s2[-1] = 0.
    w = np.minimum(s2[:-1], s2[1:])
    if mid: m = P * (np.arange(n) + .5) / n; w = np.sin(m) ** 2; c = np.append(np.cos(m), 0.)
    I, J, K = np.meshgrid(np.arange(n), np.arange(n), np.arange(n), indexing="ij"); t = (I <= J) & (J <= K); I, J, K = I[t], J[t], K[t]
    mult = np.where((I == J) & (J == K), 1., np.where((I == J) | (J == K), 3., 6.))
    if mid: return mult, (c[I] + c[J] + c[K]) / 3, (c[I] + c[J] + c[K]) / 3, w[I] + w[J] + w[K]
    return mult, (c[I] + c[J] + c[K]) / 3, (c[I + 1] + c[J + 1] + c[K + 1]) / 3, w[I] + w[J] + w[K]
memo = {}
def integral(r1, y1, r0, lam, kap, n, mid=False):    # upper bound of int S over the box
    full = lam <= 1.5; P = PI if full else min(PI, np.arccos(1 - 3 / lam) * (1 + 1e-12)); key = (P, n, mid)
    if key not in memo:
        if len(memo) > 8: memo.clear()
        memo[key] = cells(P, n, full, mid)
    mult, ghi, glo, w = memo[key]; h = P / n
    d = max(0., 1 - 2 * r1); t = r0 * (1 - y1); m0 = 1 - 2 * t * (1 - t); b = max(1 - 4 * r1, -m0)      # M/6 = m0 - b gamma
    f = np.maximum(0., 1 - lam * (1 - ghi)); on = f > 0; f, mu, W = f[on], mult[on], w[on]
    M = 6 * (m0 - b * (glo[on] if b > 0 else ghi[on])); sing = W <= 1e-15
    zero = 1.21 * (h / np.sin(h)) * h * h * (2 / 3) * f[sing] ** 1.5 * np.sqrt(M[sing] / (3 * kap))
    f2, M2, W2 = f[~sing], M[~sing], W[~sing]; z = f2 * M2 / (kap * W2); a = (-d + np.sqrt(d * d + 3 * z)) / 3
    s = f2 * a * (2 * a + d) / (3 * a + 2 * d)
    return ((mu[sing] * zero).sum() + h ** 3 * (mu[~sing] * s).sum()) / PI ** 3 * (1 + 1e-9)
def bound(box, n, mid=False):                                     # lower bound of F on the box
    r0, r1, y0, y1, lam, kap = map(float, box[:6]); assert lam >= 1 and kap > 0 and lam >= .75 * kap
    q = lambda r: (1 - .75 * kap) * r - (lam - .75 * kap) * r * r * (1 - y0 * y0)     # concave in rho
    return min(q(r0), q(r1)) - integral(r1, y1, r0, lam, kap, n, mid) - 1e-12
def cover(boxes):                                      # exact: the boxes tile [1/100,1/2] x [0,1]
    rows = {}
    for r0, r1, y0, y1 in (b[:4] for b in boxes): rows.setdefault((r0, r1), []).append((y0, y1))
    x = Q(1, 100)
    for (a, b), l in sorted(rows.items()):
        assert a == x and b > a; x = b; y = Q(0)
        for c, d in sorted(l): assert c <= y; y = max(y, d)
        assert y >= 1
    assert x == Q(1, 2)
def read(fn): return [tuple(Q(t) for t in l.split()) for l in open(fn) if l.strip() and l[0] != "#"]
if __name__ == "__main__":
    if sys.argv[1] == "find":
        from scipy.optimize import minimize
        out = []; r = Q(1, 100); x0 = [np.log(12.), np.log(.13)]; rd = lambda t: Q(round(t * 1000), 1000); width = 0.10
        def best(c, st):
            o = minimize(lambda x: -bound(c + [1 + np.exp(x[0]), np.exp(x[1])], 24, True) if .75 * np.exp(x[1]) < 1 + np.exp(x[0]) else 9, st, method="Nelder-Mead", options=dict(maxiter=60, xatol=1e-2, fatol=1e-6))
            return o.x
        while r < Q(1, 2):
            while True:
                r1 = min(Q(1, 2), max(r + Q(1, 1000), rd(float(r) * (1 + width)))); y = Q(0); row = []; ok = True; st = x0; n = 32 if r < Q(1, 10) else 48 if r < Q(1, 4) else 96
                while y < 1:
                    hy = Q(1, 4)
                    while True:
                        y1 = min(Q(1), y + hy); x = best([float(r + r1) / 2] * 2 + [float(y + y1) / 2] * 2, st); box = (r, r1, y, y1, max(Q(1), rd(1 + np.exp(x[0]))), Q(max(1, round(np.exp(x[1]) * 10000)), 10000), n)
                        if bound(box, n) > .013 * float(r1): break
                        hy /= 2
                        if hy < Q(1, 40): ok = False; break
                    if not ok: break
                    row.append(box); y = y1; st = x
                if ok: break
                width /= 1.5
                if width < .002: sys.exit("search failed at %s" % r)
            out += row; x0 = [np.log(max(1e-3, float(row[0][4]) - 1)), np.log(float(row[0][5]))]; print(float(r), float(r1), len(row), "%.4f" % min(bound(b, b[6]) / float(b[1]) for b in row), [float(t) for t in row[0][4:]], flush=True); r = r1; width *= 1.15
        cover(out); open(sys.argv[2], "w").write("# rho0 rho1 y0 y1 lambda kappa cells_per_side\n" + "".join(" ".join(map(str, b)) + "\n" for b in out)); print("boxes", len(out))
    else:
        B = read(sys.argv[2]); cover(B)
        if len(sys.argv) > 3: B = [b[:5] + (b[5] / 4, b[6]) for b in B]       # control: wrong multipliers
        v = [bound(b, int(b[6])) / float(b[1]) for b in B]; k = int(np.argmin(v)); print("boxes %d: smallest lower bound of F/rho = %.5f at rho in [%s,%s], y in [%s,%s]" % (len(B), v[k], *B[k][:4]))
        for t in (.01, .05, .1, .2, .3, .4): print("   smallest bound for rho >= %.2f: %.4f" % (t, min(x for x, b in zip(v, B) if b[0] >= t)))
        if v[k] < .01: print("REFUSED"); sys.exit(1)
        print("CERT F >= rho/100 on [1/100,1/2] x [0,1]"); print("RESULT A OK")
