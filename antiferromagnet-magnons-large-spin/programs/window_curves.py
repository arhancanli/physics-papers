"""Numbers of Figure 1 and of the table of sizes: where the proved errors are smaller than the magnon term (floating point)."""
from math import *
import numpy as np
# Gauss-Legendre nodes for each k_i in (0, pi), graded with k = pi a/(a+b), a = u^3, b = (1-u)^3, because w_k has a cone at 0 and at Q
u, wt = np.polynomial.legendre.leggauss(56); u, wt = (u+1)/2, wt/2; a, b = u**3, (1-u)**3; wt = wt*3*(u*(1-u))**2/(a+b)**2
s, c = 2*np.sin(pi*a/(a+b)/2)**2, 2*np.sin(pi*b/(a+b)/2)**2                                    # 1-cos k and 1+cos k without cancellation
s3 = lambda x: (x[:, None, None]+x[None, :, None]+x[None, None, :])/3
wt = wt[:, None, None]*wt[None, :, None]*wt[None, None, :]
w = 6*np.sqrt(s3(s)*s3(c)); c0 = pi**2/45/(2*sqrt(3))**3
def F(t): return -c0*t**4*(1+.316*t*t) if t < .1 else t*(wt*np.log(-np.expm1(-w/t))).sum()     # .316: fitted, relative error below 1e-4
G = lambda x: (1+x)*log1p(x)-x*log(x)
low = lambda S, t: t*G(450/S)/(-F(t))                    # error of (2.7) / magnon term
upp = lambda S, t: (220*t*t+4e5/S)/(-S*F(t))              # error of (2.8) / magnon term
def solve(f, t, eps):
    lo, hi = log(500.), log(1e40)
    if f(exp(lo), t) < eps: return 500.
    for _ in range(200):
        m = (lo+hi)/2; lo, hi = (m, hi) if f(exp(m), t) > eps else (lo, m)
    return exp(hi)
print('spin S above which the error is below 100, 10, 1 per cent of the magnon term S|F(T/S)|')
for t in (1., .3, .1): print('  T/S = %.1f   lower bound: %s    upper bound: %s' % (t, ' '.join('%.1e' % solve(low, t, e) for e in (1, .1, .01)), ' '.join('%.1e' % solve(upp, t, e) for e in (1, .1, .01))))
print('  Theorem 2.1 alone (error 5000), T = S: S > %.1e ; zero-point term S|e_1| > 5000: S > %.0f' % (5000/-F(1.), 5000/.2915))
print('curve "error of the lower bound = magnon term" as (log10 S, log10 T):'); pts = []
for t in 10.**np.linspace(0, -4, 17): S = solve(low, t, 1.); pts.append((log10(S), log10(S*t)))
print(' '.join('(%.3f,%.3f)' % p for p in pts))
print('curve T = S^(2/3)(ln S)^(1/3):'); print(' '.join('(%.2f,%.3f)' % (x, 2*x/3+log10(x*log(10))/3) for x in (.5, .75, 1, 1.5, 2, 3, 4, 6, 8, 10, 12, 14, 16)))
ok = 3.5e7 < solve(low, .3, 1.) < 4e7 and all(solve(upp, t, 1.) < solve(low, t, 1.) for t in (1., .3, .1, .01))
print('RESULT ok' if ok else 'RESULT FAIL')
