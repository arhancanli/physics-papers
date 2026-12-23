"""Part 6. The representation by a real Gaussian field, on the 2 x 1 and 3 x 1 clusters, charges -1, 0, 1, w(0) = 2, w = 1/|x|.
(a) the average over the field of prod_j exp(-tau (H0 + B + i sum phi_j q)) tends to exp(-beta H), error of order tau
    (the cells are independent; one cell is averaged with Gauss-Hermite quadrature);
(b) Tr K(phi) is real and positive for random fields if charge conjugation is a symmetry.
Option --control: hopping amplitudes of the Bose-Hubbard model (particle-hole symmetry is broken); (b) must fail."""
import sys, itertools
import numpy as np
from scipy.linalg import expm
control = "--control" in sys.argv; s2 = 2 ** .5
up = np.zeros((3, 3)); up[1, 0] = 1.0; up[2, 1] = s2 if control else 1.0     # -1 -> 0 -> 1
def model(n, t):
    I = np.eye(3); q = np.diag([-1.0, 0, 1]); on = lambda o, i: np.kron(np.kron(np.eye(3 ** i), o), np.eye(3 ** (n - 1 - i)))
    Q = [on(q, i) for i in range(n)]; H0 = sum(x @ x for x in Q); B = np.zeros_like(H0)
    for i in range(n - 1): k = on(up, i) @ on(up.T, i + 1); B -= t * (k + k.T)
    w = np.array([[2.0 if i == j else 1 / abs(i - j) for j in range(n)] for i in range(n)]); return Q, H0, B, w
ok = True; beta, lam = 2.0, 1.0
for n, nodes in ((2, 24), (3, 14)):
    Q, H0, B, w = model(n, .3); V = .5 * sum(w[i, j] * Q[i] @ Q[j] for i in range(n) for j in range(n)); exact = expm(-beta * (H0 + B + lam * V))
    ev, U = np.linalg.eigh(w); g = U * np.sqrt(ev) @ U.T; x, c = np.polynomial.hermite_e.hermegauss(nodes); c = c / c.sum(); err = []
    for m in (8, 16, 32):
        tau = beta / m; cell = np.zeros_like(exact, complex)
        for idx in itertools.product(range(nodes), repeat=n):
            phi = (lam / tau) ** .5 * g @ x[list(idx)]; cell += np.prod(c[list(idx)]) * expm(-tau * (H0 + B + 1j * sum(p * q for p, q in zip(phi, Q))))
        err.append(np.abs(np.linalg.matrix_power(cell, m) - exact).max())
    r = [err[0] / err[1], err[1] / err[2]]; ok &= err[2] < 2e-2 and all(1.6 < v < 2.6 for v in r)
    print(f"{n}x1: largest error for 8, 16, 32 cells: {err[0]:.2e} {err[1]:.2e} {err[2]:.2e}, ratios {r[0]:.2f} {r[1]:.2f}")
rng = np.random.default_rng(3); Q, H0, B, w = model(3, .3); ev, U = np.linalg.eigh(w); g = U * np.sqrt(ev) @ U.T; im = 0.0; low = 9e9
for trial in range(200):
    m = 12; tau = 3.0 / m; K = np.eye(27, dtype=complex); size = rng.choice([1, 3, 10, 30])
    for j in range(m): phi = size * (lam / tau) ** .5 * g @ rng.normal(size=3); K = K @ expm(-tau * (H0 + B + 1j * sum(p * q for p, q in zip(phi, Q))))
    z = np.trace(K); im = max(im, abs(z.imag) / abs(z)); low = min(low, z.real)
print(f"200 random fields: largest |Im Tr K|/|Tr K| = {im:.1e}, smallest Re Tr K = {low:.4f}"); ok &= im < 1e-12 and low > 0
print("RESULT part6", "PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
