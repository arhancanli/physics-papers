"""The main term of the lower bound (Section 6, step 4, formula (6.5)): sqrt(n) E_{mu_1}[X psi], computed from the product formulas for the
tilted measure, against its limit c_psi (floating point; a test, not part of any proof). The term is negative for short chains."""
import math, sys
import numpy as np
ok = True
for z in (2, 4, 6):
    r = z + 1.; rho = z / r; limit = rho**1.5 * (1 - rho)**.5 * math.exp(math.pi**2 / 6) / r
    for n in (10, 100, 1000, 10**4, 10**5, 10**6):
        W = n - 1 + 2 / r; w = 1 / W; w0 = w / r; y = np.arange(1, n + 1); a = 1 - w0 - w * (y - 1)
        lo, hi = math.pi / (n + 1), math.pi / (n - 1)
        for _ in range(200):
            b = (lo + hi) / 2
            if math.cos(b * (n + 1) / 2) + z * math.cos(b * (n - 1) / 2) > 0: lo = b
            else: hi = b
        kap = 4 * math.sin(b / 2)**2; ph = np.cos(b * (y - (n + 1) / 2)); be = math.sqrt(kap * W / (rho * (1 - rho)))
        g = np.exp(be * a); t = rho * g / (1 - rho + rho * g); t[0] = 1.                                  # tilted densities, site 1 occupied
        logZ = np.log(1 - rho + rho * g[1:]).sum() + be * a[0] - be * rho * a.sum()
        EX = ((t - rho) * a).sum(); EY = ((t - rho) * ph).sum(); cov = (t * (1 - t) * a * ph).sum()
        val = math.sqrt(n) * rho * math.exp(logZ - be / 2) * (math.expm1(be * w0) * (cov + EX * EY) - ph[0] * math.exp(be * w0) * EX)
        print("z=%d n=%d  sqrt(n) E[X psi] = %.5f   limit %.5f" % (z, n, val, limit), flush=True)
    ok &= abs(val - limit) < .01
print("RESULT main_term", "passed" if ok else "FAILED"); sys.exit(0 if ok else 1)
