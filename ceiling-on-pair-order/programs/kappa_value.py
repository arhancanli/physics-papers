"""Value of kappa(alpha) in ordinary floating point (no proof): forward-backward iteration p = probability of state 1 of the path measure; the
first-order constant; the alpha with kappa = 1 (the end of the method); lower bound by explicit p."""
import numpy as np
from scipy.optimize import brentq
def kappa(al, n=1000, it=200):
    d = 1/n; p = np.linspace(.97, .03, n)
    for _ in range(it+1):
        a, b = np.log(1-p), np.log(p); s = (a+b)/2; h = (a-b)/2; D = np.hypot(h, al); c, sn = np.cosh(d*D), np.sinh(d*D)/D
        U = np.exp(d*s)[:, None, None]*np.moveaxis(np.array([[c+h*sn, al*sn], [al*sn, c-h*sn]]), 2, 0)
        y = [np.array([0., 1.])]; z = [np.array([1., 0.])]
        for u in U: y.append(u@y[-1])
        for u in U[::-1]: z.append(u@z[-1])
        z = z[::-1]; V = y[-1][0]; m = np.array([y[i][1]*z[i][1] for i in range(n+1)])/V; p = np.clip((m[1:]+m[:-1])/2, 1e-9, 1-1e-9)
    return V
if __name__ == "__main__":
    k1, k, a = kappa(1e-4)/1e-4, kappa(1/.78), brentq(lambda x: kappa(x, 200, 80)-1, 1.2, 1.4, xtol=1e-6)
    print("kappa(alpha)/alpha for alpha to 0: %.4f;  kappa(1/0.78) = %.4f;  kappa = 1 at alpha = %.4f, that is T/S = %.4f" % (k1, k, a, 1/a))
    print("RESULT kappa_value:", "ended" if .98 < k < .9939 else "FAILED")
