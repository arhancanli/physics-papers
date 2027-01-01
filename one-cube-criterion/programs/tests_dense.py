"""Second program, written in another way (Kronecker products, full diagonalisation): ring of 6, 3x3 torus.
Tests t <= T - m^2 <= 2t, the bound at the start, and the norms behind the exchange bound for fields up to 12."""
import math, sys
import numpy as np
rng = np.random.default_rng(7)
up = np.array([[0., 0.], [1., 0.]]); I = np.eye(2)          # basis (empty, full)
def at(o, x, n):
    M = np.array([[1.]])
    for k in range(n): M = np.kron(M, o if k == x else I)
    return M
def system(n, bonds, D, mu, lam):
    P = [at(up, x, n) for x in range(n)]; Nn = [p @ p.T for p in P]; H = np.zeros((2**n, 2**n)); Id = np.eye(2**n)
    d = [np.diag(k) - .5 for k in Nn]
    for x, y in bonds: h = P[x] @ P[y].T; H += -(h + h.T) + np.diag(2 * D * d[x] * d[y])
    for x in range(n): H += -mu * Nn[x] - lam * (P[x] + P[x].T)
    e, v = np.linalg.eigh(H); return P, Nn, H - e[0] * Id, np.abs(v[:, 0])
ring = [(i, (i + 1) % 6) for i in range(6)]
sq = sorted({tuple(sorted((3 * i + j, 3 * ((i + a) % 3) + (j + b) % 3))) for i in range(3) for j in range(3) for a, b in ((1, 0), (0, 1))})
bad = tests = 0; quot = 0.
for n, bonds in ((6, ring), (9, sq)):
    for _ in range(3 if n == 9 else 30):
        D, mu, lam = rng.uniform(-1, 1), rng.uniform(-12, 12), rng.uniform(1 / n, 1)
        P, Nn, A, g = system(n, bonds, D, mu, lam); m = g @ (P[0] + P[0].T) @ g
        for size in (1, 2, 3):
            b = range(size); R = sum(P[x] + P[x].T for x in b) @ g / size; Y = sum(P[x] - P[x].T for x in b) @ g / size
            t, T = Y @ Y, R @ R + Y @ Y; tests += 3
            bad += int(t > T - m * m + 1e-10) + int(T - m * m > 2 * t + 1e-10) + int(t > 5 / math.sqrt(lam) / size)
        f = Nn[0] @ g
        for k in range(1, 9):
            f = A @ f; q = np.linalg.norm(f) / (48.**k * math.factorial(k)); quot = max(quot, q); tests += 1; bad += int(q > 1)
bond = max(np.abs(np.linalg.eigvalsh(np.array([[D/2,0,0,0],[0,-D/2,-1,0],[0,-1,-D/2,0],[0,0,0,D/2]]))).max() for D in np.linspace(-1, 1, 201))
count = 2 * (6 * bond + 12 / 2 + 1)   # two times the sum of the norms of the terms that meet a site: 6 bonds, field (centred), source
print(f"norm of a bond term at most {bond:.3f}; 2(6*{bond:.1f} + 12/2 + 1) = {count:.1f} <= 48: {count <= 48}; with |mu| = 28: {2*(6*bond+14+1):.1f}")
print(f"{tests} tests, {bad} violations; largest |A^k n_x psi| / (48^k k!) = {quot:.3f}")
worst = -1.                                                                    # control: |D| > 1
for lam in (.02, .05, .2):
    P, Nn, A, g = system(9, sq, -1.6, 0., lam); m = g @ (P[0] + P[0].T) @ g
    for x in range(1, 9): worst = max(worst, abs(g @ (P[0] + P[0].T) @ (P[x] + P[x].T) @ g - m * m) - ((P[0] - P[0].T) @ g) @ ((P[x] - P[x].T) @ g))
control = worst > 1e-6; print(f"control D = -1.6: |<RR> - m^2| <= <YY> must fail: {bool(control)} (by {worst:.4f})"); ok = bad == 0 and count <= 48 and control; print("RESULT", "PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
