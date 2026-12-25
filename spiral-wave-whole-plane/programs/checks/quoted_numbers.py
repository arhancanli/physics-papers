"""Numbers that the paper quotes and that the logs of programs 1 and 2 do not print, or print with too few digits.   usage: python3 quoted_numbers.py OUT2   (OUT2: output folder of program2/run_all2.sh)"""
import sys, os, resource, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "program2"))
import weight as wg
D = lambda f: np.load(os.path.join(sys.argv[1], f)); ser, res, tail = D("ser.npz"), D("res.npz"), D("tail.npz")
g = np.arange(1, 121.01, .05); s = max(wg.ell(r) for r in g)+.03*.025                 # maximum on a grid plus slope*half step
print("Lemma 4.1: l60 %.6f, sup of (log W)' on [1,121] <= %.5f, lambda = exp(sup/4) <= %.6f" % (wg.L60, s, np.exp(s/4)))
g = np.arange(1, 60, .002); l = np.array([min(.03*(r-1), wg.ell_inf(r)) for r in g]); w = np.exp(np.cumsum(l)*.002); i = w.argmin()
print("Section 8: weight of program 1 has the minimum %.3f at r = %.2f, 1/sqrt(minimum) = %.3f" % (w[i], g[i], w[i]**-.5))
Q = ser["Q"][0, 0]; print("Certificate 3.2: |Q_1| = %.6f" % abs(Q[int(ser["N"])+1]))
print("Certificate 6.1: s_0 = %.4e, s_1 = %.10f, factors %.4e, %.4e, %.4e" % tuple(float(res[k]) for k in ("s0", "s1", "r0", "r1", "b2")))
b = dict(zip([str(x) for x in tail["names"]], tail["best"])); print("Certificate 5.9: |T_0| (low modes) <= %.2e" % b["T0lo"])
r = np.linspace(60, 100, 1001); t = (r-60)/40; ch = 3*t*t-2*t**3
print("Lemma 5.10: x_1, x_2, x_3 <= " + ", ".join("%.4e" % max((ch/r**j).max()+.02*(.0375*60.**-j+j*60.**(-j-1)), 100.**-j) for j in (1, 2, 3)))
print("Table 2: bound for S in program 1: 10 sqrt(1+(1.250+0.289)^2) = %.2f" % (10*np.hypot(1, 1.539)))
print("RESULT quoted numbers done (%.0f MB)" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**(20 if sys.platform == "darwin" else 10)))
