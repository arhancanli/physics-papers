# Two bosons with a hard core in the wide trap x^2/2 in R^3: the shift 4 pi a <delta>/eps on which the theorem on hard spheres rests.
# Relative motion y = x1 - x2, radial part u: -u'' + (r^2/4 + l(l+1)/r^2 + eps^2 v(eps r)) u = e u. Without force e = 3/2, 7/2, ...
# Formula: eps (e - 3/2) -> 4 pi a phi(0)^2 = a sqrt(2/pi), a = scattering length of -Laplace + v. Floating point, no part of a proof.
import sys, resource
import numpy as np
from math import gamma, pi, sqrt
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
bad = 0
def ck(ok, t):
    global bad; bad += (not ok); print(("    pass | " if ok else "    FAIL | ") + t, flush=True)
def end(e, r0, pot, l, u0):
    return solve_ivp(lambda r, u: [u[1], (r * r / 4 + l * (l + 1) / r**2 + pot(r) - e) * u[0]], (r0, 9.), u0, rtol=1e-10, atol=1e-30).y[0, -1]
# scattering length of v = 1/r^12 from the equation at energy zero, started inside; a = r - u/u'
s = solve_ivp(lambda r, u: [u[1], u[0] / r**12], (.35, 400.), (1., .35**-6), rtol=1e-11, atol=1e-200, method="LSODA"); a12 = 400. - s.y[0, -1] / s.y[1, -1]
print("Two bosons, wide trap x^2/2, relative motion")
print("  scattering length of 1/r^12: %.5f" % a12)
ck(abs(a12 - .1**.2 * gamma(.9) / gamma(1.1)) < 1e-4, "closed form 10^(-1/5) Gamma(9/10)/Gamma(11/10)")
hard = lambda ep: (1 / ep, lambda r: 0., (0., 1.))
soft = lambda ep: (.45 / ep, lambda r: ep**2 / (ep * r) ** 12, (1., ep / .45**6))
for name, a, f in (("hard spheres of diameter 1", 1., hard), ("force g/r^12, g = 1", a12, soft)):
    q, lev = [], []
    for ep in (20., 40., 80.):
        r0, pot, u0 = f(ep); z = brentq(lambda e: end(e, r0, pot, 0, u0), 1.5, 1.9, xtol=1e-12); q.append((z - 1.5) * ep); lev.append(z)
    x, th = 2 * q[2] - q[1], a * sqrt(2 / pi)
    print("  %s: eps (e - 3/2) at eps = 20, 40, 80: %.4f %.4f %.4f, extrapolated %.4f, formula %.4f" % (name, *q, x, th))
    ck(abs(x - th) < 3e-3 * th, "formula"); ck(abs(x - th / 2) > .1, "control: half of the formula refused")
    ck(lev[0] > lev[1] > lev[2], "the scaled level goes down when the trap is widened")
z = brentq(lambda e: end(e, 1 / 20., lambda r: 0., 2, (0., 1.)), 3.3, 3.7, xtol=1e-12)
ck(abs(z - 3.5) * 20 < 1e-2, "angular momentum 2, hard spheres: phi(0) = 0 and eps times the shift is %.1e" % (20 * (z - 3.5)))
m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss; m /= 2**20 if sys.platform == "darwin" else 2**10
print("peak %.0f MB | %s" % (m, "FAILED" if bad else "ALL PASSED")); sys.exit(bad > 0)
