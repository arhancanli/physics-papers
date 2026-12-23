"""Lemma 3.1: A(phi) = least value of sum_z |F(z)|^2 / int |F|^2 over F in the two lowest Landau levels, quasi-periodic on a cell m x m,
phi = p/m; and the constant c_* of Theorem 1.2.  Landau-gauge orbitals; the continuum scalar products are exact.  Floating point: an illustration.
A grid of characters is searched, so the printed A is an upper bound of the true minimum.   usage: sampling.py p/m [p/m ...]"""
import sys, numpy as np
pi = np.pi; theta = lambda x: np.exp(-pi*np.arange(-60, 61)**2/(2*x)).sum()**2
def least(p, m, G=8):
    phi, n = p/m, p*m; z = np.arange(m); best = 9.
    for a in np.arange(G)/G:
        for b in 2*pi*np.arange(G)/G:
            F = np.zeros((m, m, 2, n), complex)
            for k in range(-8*n, 8*n+1):
                u = z+(k+a)/(phi*m); e = np.exp(2j*pi*(k+a)*z/m)[:, None]*np.exp(-1j*b*(k//n)-pi*phi*u*u)[None]
                F[:, :, 0, k % n] += e; F[:, :, 1, k % n] += e*u[None]
            F[:, :, 0] /= np.sqrt(m/np.sqrt(2*phi)); F[:, :, 1] /= np.sqrt(m/(4*pi*phi*np.sqrt(2*phi)))
            F = F.reshape(m*m, 2*n); best = min(best, np.linalg.eigvalsh(F.conj().T@F)[0])
    return abs(best) if abs(best) < 1e-9 else best
ok = True
for s in sys.argv[1:]:
    p, m = map(int, s.split('/')); phi = p/m; A = least(p, m); beta = (2-theta(1-phi))/(1-phi); m0 = beta*A/(2*pi*phi*theta(phi))
    k = np.arange(-12, 13); X, Y = np.meshgrid(k, k); b1 = (abs(X)*np.exp(-pi/2*(1-phi)*(X*X+Y*Y))).sum(); c = pi*phi*m0**2/(2*b1**2)
    print('flux %s: A = %.4f, beta/t = %.4f, m0/t = %.4f, b1 = %.4f, c_* = %.4f' % (s, A, beta, m0, b1, c)); ok = ok and (A > 1e-3) == (phi < .5)
print('RESULT sampling %s' % ('OK' if ok else 'FAIL'))
