# Section 6.5 on random Hermitian matrices M, X (12 x 12): formula (6.8) for the derivative of q(M), formula (6.9), and the inequality for q used in Section 6.6.
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.check()
import numpy as np
rng = np.random.default_rng(7); H = lambda n: (lambda a: (a+a.conj().T)/2)(rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)))
s, ws = np.polynomial.legendre.leggauss(40); s, ws = s/2, ws/2
fun = lambda M, f: (lambda e, U: (U*f(e))@U.conj().T)(*np.linalg.eigh(M)); r1 = r2 = 0
for trial in range(20):
    M, X, mu, eta = H(12), H(12), rng.normal(), rng.uniform(0.3, 1.5); q = lambda m: 1/(1+np.exp(-(m-mu)/eta))
    w = lambda a: fun(M, lambda m: np.exp(a*(m-mu)/eta)/(2*np.cosh((m-mu)/2/eta))/np.sqrt(eta)); W = {a: w(a) for a in s}
    lhs = sum(g*W[a]@X@w(-a) for a, g in zip(s, ws)); h = 1e-5; num = (fun(M+h*X, q)-fun(M-h*X, q))/(2*h); r1 = max(r1, abs(lhs-num).max()/abs(num).max())
    C = M@X-X@M; rhs = w(0)@X@w(0)
    for a, g in zip(s, ws):
        for b, k in zip(s, ws): t = a*(b+0.5); rhs = rhs+g*a*k*(w(t)@C@w(-t))/eta     # inner integral over s' from 0 to s
    r2 = max(r2, abs(lhs-rhs).max()/abs(lhs).max())
print('(6.8) against a difference quotient: %.1e   (6.9): %.1e' % (r1, r2))
c, m = 1., np.linspace(-60, 20, 800001); bad = 0
for eta in (0.2, 0.1, 0.05, 0.02):
    z = np.clip((m-2.5*c)/eta, -700, 700); q = 1/(1+np.exp(-z)); d = ((2*m-2.25*c-0.5*c)*q).min()*np.exp(c/eta); bad = min(bad, d)
    print('eta = %.2f: smallest value of (2m - 9c/4) q - (c/2) q, times exp(c/eta): %.2e' % (eta, d))
good = r1 < 1e-6 and r2 < 1e-10 and bad > -1
print('RESULT a4 %s   memory %.0f MB' % ('PASSED' if good else 'FAILED', guard.mem())); sys.exit(0 if good else 1)
