# Constants of the paper by numerical integration (floating point).
import numpy as np
from scipy.integrate import quad
ok = True
def check(name, a, b, tol=1e-6):
    global ok; good = abs(a-b) <= tol*max(1, abs(b)); ok = ok and good; print("%-74s %.8f  %.8f  %s" % (name, a, b, "ok" if good else "FAIL"))
# (1) e^2 sum_pol int (v_k.w)^2/|k|^2 dk = (2 alpha/3 pi) |w|^2 log(Lam/sig), with explicit polarisation vectors
t, g = np.polynomial.legendre.leggauss(20); ph = 2*np.pi*np.arange(40)/40; W = np.array([0.3, -0.5, 0.7]); s = 0
for c, gg in zip(t, g):
    for p in ph:
        sn = np.sqrt(1-c*c); e1 = np.array([c*np.cos(p), c*np.sin(p), -sn]); e2 = np.array([-np.sin(p), np.cos(p), 0]); s += gg*2*np.pi/40*((e1@W)**2+(e2@W)**2)
check("coefficient in Lemma 3.4, times pi/alpha", 4*np.pi/((2*np.pi)**3*2)*s/(W@W)*np.pi, 2/3)
# (2) the kernel -1/(2 pi^2 q^2) and the momentum functions of 1s, 2s: (P^2/2 - E) phi + V*phi = 0 at some P
f1 = lambda Q: 2*np.sqrt(2)/np.pi/(1+Q*Q)**2
f2 = lambda Q: 16/np.pi*(1-4*Q*Q)/(1+4*Q*Q)**3        # sign irrelevant
for nm, f, E in (("1s", f1, -.5), ("2s", f2, -.125)):
    check("norm of "+nm, quad(lambda Q: 4*np.pi*Q*Q*f(Q)**2, 0, np.inf)[0], 1)
    for P in (0.4, 1.3):
        h = lambda Q: Q*f(Q)*np.log(abs((P+Q)/(P-Q)))/P
        I = quad(h, 0, P, limit=400)[0]+quad(h, P, 4*P, limit=400)[0]+quad(h, 4*P, np.inf, limit=400)[0]
        check("momentum equation %s at P = %.1f" % (nm, P), (P*P/2-E)*f(P)-I/np.pi, 0, 1e-6)
# (3) |int phi|^2 = (2 pi)^3 |phi_n0(0)|^2 = (2 pi)^3/(pi n^3)
for n, f in ((1, f1), (2, f2)):
    check("(int phi_%ds)^2/(2 pi)^3 times pi n^3" % n, quad(lambda Q: 4*np.pi*Q*Q*f(Q), 0, np.inf, limit=400)[0]**2/(2*np.pi)**3*np.pi*n**3, 1, 1e-6)
# (4) kernel (alpha^2/6 pi^3) log(Lam/sig), log = 2 log(1/alpha), |phi_2s(0)|^2 = 1/(8 pi)
check("coefficient of alpha^5 log(1/alpha) for n = 2", 1/(6*np.pi**3)*2*(2*np.pi)**3/(8*np.pi), 1/(3*np.pi))
# (5) the matrix element in Corollary 1.3 and the width of 2p
check("<phi_2s, sgn(x3) phi_2p0>", quad(lambda r: r**3*(2-r)*np.exp(-r)/16, 0, 80)[0], -.75)
M = quad(lambda r: 2*np.exp(-r)*r**4*np.exp(-r/2)/(2*np.sqrt(6)), 0, 80)[0]
check("width of 2p / alpha^5 = (4/3)(3/8)^3 M^2/3", 4/3*(3/8)**3*M*M/3, (2/3)**8)
# (6) the size of the leading term at alpha = 1/137.036, for the remark on nature
al = 1/137.035999; mc2 = 1.23558996e14
check("alpha^5 log(1/alpha)/(3 pi) mc^2/h in MHz", al**5*np.log(1/al)/(3*np.pi)*mc2, 1335, 1e-3)
print("RESULT ok" if ok else "RESULT fail")
