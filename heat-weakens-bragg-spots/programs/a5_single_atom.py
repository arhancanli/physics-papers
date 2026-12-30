"""One atom in a frame (clamped block with L = 1, d = 3: six bonds; one component, mass 1), V'' = 0.02 for |eta| < 1 and 60 outside: the mean amplitude <cos Qq> can be negative.
Diagonalisation on a sinc grid with two spacings; for comparison infinitely high walls at |q| = 1: sin(Q)/Q for high T, pi^2 sin(Q)/(Q (pi^2 - Q^2)) at T = 0."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard(150)
import numpy as np
Q = np.arange(0.02, 8.0, 0.02)
for n in (240, 360):
    x = np.linspace(-2.4, 2.4, n); h = x[1]-x[0]; D = np.arange(n)[:, None]-np.arange(n)[None, :]; a = abs(x); V = np.where(a < 1, 0.01*a*a, 0.01+0.02*(a-1)+30*(a-1)**2)
    E, v = np.linalg.eigh(np.where(D == 0, np.pi**2/3, 2*(-1.0)**D/np.where(D == 0, 1, D)**2)/(2*h*h)+np.diag(6*V))
    for T in (0.0, 5.0):
        w = np.exp(-(E-E[0])/T) if T > 0 else (np.arange(n) == 0)*1.0; c = np.cos(np.outer(Q, x))@((v*v)@(w/w.sum())); i = c.argmin(); print('single n=%d T=%g smallest=%.4f at Q=%.2f' % (n, T, c[i], Q[i]))
s = np.sin(Q)/Q; g = np.pi**2*s/(np.pi**2-Q*Q); print('walls high T smallest=%.4f T=0 smallest=%.4f' % (s.min(), g.min()))
print('RESULT done MB=%.0f' % check(150))
