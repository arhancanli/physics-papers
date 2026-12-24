"""Order kappa^2 of the vacuum energy, hard-core bosons, full photon propagator of Z^4 (Remark 4.7).

The only currents with two spatial steps are rectangles 1 x T (one spatial step, T time steps); six per lattice
site.  Q_T is their energy, so the coefficient of kappa^2 is a_1(e^2) = 6 sum_T kappa_t^(2T) exp(-e^2 Q_T).
The paper: Q_T = T/6 + O(1), hence radius of convergence exactly 12 log(1/kappa_t).
The program computes Q_T and the ratios of successive coefficients of a_1.  Floating point."""
import numpy as np, math
from scipy.special import ive
x, w = np.polynomial.legendre.leggauss(40)
edges = np.concatenate([[0.0], 2.0 ** np.arange(-6, 24)])
T = np.concatenate([(b - a) / 2 * x + (a + b) / 2 for a, b in zip(edges[:-1], edges[1:])])
Wt = np.concatenate([(b - a) / 2 * w for a, b in zip(edges[:-1], edges[1:])])
TM = 2000
g0 = np.array([np.sum(Wt * ive(s, 2 * T) * ive(0, 2 * T) ** 3) for s in range(TM + 1)])
g1 = np.array([np.sum(Wt * ive(s, 2 * T) * ive(0, 2 * T) ** 2 * ive(1, 2 * T)) for s in range(TM + 1)])
D = g0 - g1                                             # G(s,0) - G(s,e); tail of the integral cancels to high order
print("sum over s of G(s,0)-G(s,e) = %.6f (must be V(0)-V(e) = 1/6)" % (D[0] + 2 * D[1:].sum()))
Q = np.zeros(TM + 1)
for h in range(1, TM + 1):
    s = np.arange(1, h); time = h * D[0] + 2 * np.sum((h - s) * D[1:h])
    Q[h] = time + g0[0] - g0[h]
print("Q_1 = %.5f, Q_T - T/6 at T = 10, 100, 1000: %.5f %.5f %.5f" % (Q[1], *(Q[t] - t / 6 for t in (10, 100, 1000))))
ok = abs(D[0] + 2 * D[1:].sum() - 1 / 6) < 1e-4
lgam = lambda n: math.lgamma(n + 1)
for kt in (0.05, 0.3, 0.6):
    M = -math.log(kt); h = np.arange(1, TM + 1)
    def logA(n): v = -2 * M * h + n * np.log(Q[1:]) - lgam(n); m = v.max(); return m + math.log(np.exp(v - m).sum())
    r = [math.exp(logA(n - 1) - logA(n)) for n in (10, 100, 400)]
    ok &= abs(r[-1] / (12 * M) - 1) < .01
    print("kappa_t = %.2f: |coefficient n-1 / coefficient n| at n = 10, 100, 400: %.4f %.4f %.4f; 12 log(1/kappa_t) = %.4f" % (kt, *r, 12 * M))
print("RESULT second_order", "passed" if ok else "FAILED")
