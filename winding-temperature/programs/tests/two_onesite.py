# Set two (floating point): Lemma 4.3 for one rotor in 162 random potentials, the convexity behind it, and the coefficients of the series in its proof.
# Control: with 1.002 b_T the inequality must fail for the free rotor. Below 100 MB.
import numpy as np, resource
from math import tanh, sqrt, factorial
def b_of(U, T):
    lo, hi = 0.0, U/4/T+2.0
    for _ in range(200): m = (lo+hi)/2; lo, hi = (m, hi) if m*tanh(m) < U/4/T else (lo, m)
    return tanh(lo)/lo
def ratio(seed, U, T, amp, n=25):
    rng = np.random.default_rng(seed); k = np.arange(-n, n+1); H = np.diag(U/2*k**2).astype(complex)
    for m in range(1, 5):
        c = amp*(rng.normal()+1j*rng.normal()); H += np.diag(np.full(2*n+1-m, c), m)+np.diag(np.full(2*n+1-m, np.conj(c)), -m)
    E, W = np.linalg.eigh(H); p = np.exp(-(E-E[0])/T); p /= p.sum(); u = W.conj().T@np.diag(np.ones(2*n), -1)@W
    dE = E[:, None]-E[None, :]; dp = p[None, :]-p[:, None]; f = np.where(abs(dE) > 1e-9, dp*T/np.where(abs(dE) > 1e-9, dE, 1), (p[:, None]+p[None, :])/2)
    return (abs(u)**2*f).sum()/b_of(U, T)
r = [(ratio(s, U, T, a), a) for s in range(6) for U in (.2, 1, 5) for T in (.1, .5, 2) for a in (0, .3, 2)]; worst = min(r)[0]; free = min(x for x, a in r if a == 0)
z = np.linspace(1e-3, 12, 200001); sl = np.diff(np.tanh(z)/z)/np.diff(z*np.tanh(z)); cv = np.diff(sl).min()
co = min(2**(2*j+1)-2*j*(2*j+2) for j in range(1, 60)); s2 = max(abs(sum(1/factorial(2*i+1)/factorial(2*(j-i)+1) for i in range(j+1))*factorial(2*j+2)/2**(2*j+1)-1) for j in range(0, 30))
print('smallest E|ubar|^2/b_T over %d potentials %.5f (must be >= 1); free rotor %.5f ; smallest increase of the slope %.1e ; coefficients %d, S^2 series error %.0e' % (len(r), worst, free, cv, co, s2))
ok = worst > 1-1e-9 and cv > -1e-9 and co >= 0 and s2 < 1e-12; ctl = free < 1.002
print('control refused' if ctl else 'FAIL control accepted', '1.002 b_T'); print('RESULT', 'PASS' if ok and ctl else 'FAIL', 'MB %.0f' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
