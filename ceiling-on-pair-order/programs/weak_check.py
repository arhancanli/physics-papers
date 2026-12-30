"""Program 2 for the numerical table (1.4) (floating point): own midpoint grid in k, cosine matrices, Simpson rule in tau, own grid in mu;
and the closed form: 2T tanh^d(m/2) against (T/4.5)^4 (cubic, T <= 3.9) and (T/2.7)^3 (square, T <= 2.34)."""
import numpy as np
def N(d, T, mu, n, nt=40):
    b = 1/T; k = np.pi*(np.arange(n)+.5)/n; e1 = -2*np.cos(k); X = np.arange(n); M = np.cos(np.outer(X, k))/n; e = e1; m = np.where(X == 0, 1., 2.); w = m
    for _ in range(d-1): e = np.add.outer(e, e1); w = np.multiply.outer(w, m)
    s = np.ones(nt+1); s[1:-1:2] = 4; s[2:-1:2] = 2; s *= b/nt/3; tot = 0; p, q = np.maximum(e-mu, 0), np.minimum(e-mu, 0)
    for ti, si in zip(np.linspace(0, b, nt+1), s):
        F = np.where(e > mu, np.exp(-ti*p)/(1+np.exp(-b*p)), np.exp((b-ti)*q)/(1+np.exp(b*q)))
        for ax in range(d): F = np.moveaxis(np.tensordot(M, F, axes=(1, ax)), 0, ax)
        tot += si*(abs(F)*w).sum()
    return tot
ok = True
for d, T, n, claim in ((3, 3.9, 12, 2/6.6), (3, 3., 14, 2/6.6), (3, 2.5, 16, 2/3.4), (3, 2., 18, 2/3.4), (3, 1.5, 22, 2/2.1), (3, 1.2, 26, 2/1.), (3, 1., 30, 2/1.), (2, 2., 24, 2/4.8), (2, 1.4, 30, 2/1.7), (2, 1., 40, 2/1.7), (2, .7, 50, 2/.6), (2, .5, 60, 2/.6)):
    v = max((N(d, T, m, n), m) for m in np.r_[np.arange(0, 1.5, .125), np.arange(1.5, 2*d+2, .75)]); ok &= v[0] < claim
    print("d", d, "T/t", T, "N = %.5f at mu = %.3f, allowed %.5f" % (v[0], v[1], claim), flush=True)
for d, cap, C, p in ((3, 3.9, 4.5, 4), (2, 2.34, 2.7, 3)):
    T = np.geomspace(1e-4, cap, 4000); r = (2*T*np.tanh(np.arcsinh(np.pi*T/4/d)/2)**d/(T/C)**p).min(); ok &= r > 1
    print("d", d, "smallest ratio of the closed form to (T/%.1f)^%d: %.4f" % (C, p, r))
print("RESULT weak_check:", "PASSED" if ok else "FAILED")
