"""Program 1 for Lemma 9: kappa(alpha) <= bound, rigorous rounding.
Value function v_l(y) = sup over p of the final component 0, start vector y >= 0, remaining time l.  v_l is convex, homogeneous of degree 1, increasing.
Upper bound: values at the nodes y = (1-r_i, r_i), chords between the nodes.  One step of length delta, mean value q of p in the cell [q_j, q_{j+1}]:
   y0' <= (a_j + ch) y0 + sh y1,   y1' <= (b_j + ch) y1 + sh y0,   a_j >= (1-q_j)^delta,  b_j >= q_{j+1}^delta,  ch >= cosh(alpha delta)-1,  sh >= sinh(alpha delta).
The constants a_j, b_j, ch, sh are upper ends of balls (python-flint).  All other operations are sums and products of nonnegative doubles
(relative error below 2^-52 each, fewer than 12 in a row; factor UP = 1 + 1e-12 per step) and one division for the place R in the grid.  The absolute error
of R is below 5e-15; it changes a value by less than 5e-15 S times the largest slope of the chords (S < 6); the term 1e-13 (1 + largest slope) per step covers this.
usage: kappa_cells.py ; --control uses alpha = 1.30, where kappa > 1 and nothing below 1 may come out."""
import sys, numpy as np
from flint import arb, ctx
ctx.prec = 80
def top(x): return np.nextafter(float(x.upper()), np.inf)
def bound(al, N, M, J):
    d = arb(1)/N; ch = top((al*d).cosh()-1); sh = top((al*d).sinh()); UP = 1+1e-12
    q = np.sin(np.linspace(0, np.pi/2, J+1))**2; q[0], q[-1] = 0., 1.
    b = np.array([1. if j == J-1 else top((d*arb(float(q[j+1])).log()).exp()) for j in range(J)])
    a = np.array([1. if j == 0 else top((d*(1-arb(float(q[j]))).log()).exp()) for j in range(J)])
    r = np.sin(np.linspace(0, np.pi/2, M+1))**2; r[0], r[-1] = 0., 1.
    v = np.nextafter(1-r, 2); v[-1] = 1e-300; y0 = np.nextafter(1-r, 2)[:, None]; y1 = r[:, None]
    A = (a[None, :]+ch)*y0+sh*y1; B = (b[None, :]+ch)*y1+sh*y0; S = A+B; R = B/S
    i = np.clip(np.searchsorted(r, R, side="right")-1, 0, M-1); w = np.clip((R-r[i])/(r[i+1]-r[i]), 0, 1)
    assert S.max() < 6
    for _ in range(N): v = (S*((1-w)*v[i]+w*v[i+1])).max(1)*UP+1e-13*(1+np.abs(np.diff(v)/np.diff(r)).max())
    return v[-1]
if __name__ == "__main__":
    if "--control" in sys.argv:
        k = bound(arb(13)/10, 500, 500, 3000); print("kappa(1.30) <= %.6f" % k)
        print("CONTROL not provable, as it must be" if k >= 1 else "CONTROL PASSED: ERROR"); sys.exit(1)
    k1, k2 = bound(arb(100)/78, 500, 500, 3000), bound(arb(1285)/1000, 500, 500, 3000)
    ok = k1 < .994 and k2 < 1
    print("RESULT kappa_cells:", "PROVED" if ok else "NOT PROVED", "kappa(1/0.78) <= %.6f, kappa(1.285) <= %.6f" % (k1, k2)); sys.exit(0 if ok else 1)
