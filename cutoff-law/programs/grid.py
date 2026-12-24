# Third check: Crank-Nicolson scheme for the partial differential equation itself (length gauge, grid, large box).  usage: python grid.py
import numpy as np
from scipy.linalg.lapack import zgtsv
L = .1; w = .04; E = 2 / (7.5 * np.log(1 / w)); f = lambda s: np.cos(L * np.logaddexp(0, s / L)) / (1 + np.exp(-s / L))
def pde(dx, dt, smin=-1.6, smax=7.5, X=420.):
    n = 2 * int(X / dx) + 1; c = n // 2; x = (np.arange(n) - c) * dx; psi = np.exp(-np.arcsinh(dx) * abs(np.arange(n) - c)).astype(complex); psi /= np.sqrt(np.sum(abs(psi) ** 2) * dx)
    d0 = np.full(n, 1 / dx ** 2); d0[c] -= 1 / dx; o = np.full(n - 1, -.5 / dx ** 2); N = int(round((smax - smin) / w / dt)); out = np.empty((N + 1, 3), complex)
    for k in range(N + 1):
        t = smin / w + k * dt; out[k] = (psi[c], (psi[c + 1] - psi[c - 1]) / (2 * dx), t); h = d0 + E * f(w * (t + dt / 2)) * x; b = (1 - .5j * dt * h) * psi; b[1:] -= .5j * dt * o * psi[:-1]; b[:-1] -= .5j * dt * o * psi[1:]
        psi = zgtsv(.5j * dt * o, 1 + .5j * dt * h, .5j * dt * o, b)[3]
    return np.real(out[:, 2]), out[:, 0], out[:, 1]
for dx, dt in ((.1, .04), (.05, .02)):
    t, y, x = pde(dx, dt); a = -2 * np.real(np.conj(y) * x) * np.exp(-(w * t - 4.4) ** 2 / 2 / .45 ** 2)
    print("GRID dx=%.2f log10 S at Omega=0.8 1.6 4.0 4.8 5.2:" % dx, " ".join("%.2f" % z for z in np.log10([abs(np.sum(a * np.exp(1j * o * t)) * (t[1] - t[0])) ** 2 for o in (.8, 1.6, 4., 4.8, 5.2)])), flush=True)
print("GRID DONE")
