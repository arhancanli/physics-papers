"""Test in double precision (not part of the proof): Lemma 2.2 and formula (2.7) by brute force on six plaquettes.
The second-order Hamiltonian of two blocks (pairs on 6 plaquettes, 64 states) is diagonalised with inner contacts of weight 1 and outer
contacts of weight eps, and the levels are compared with the closed formulas.   python six_plaquettes.py e44 e22 e24 X"""
import sys, numpy as np
e44, e22, e24, X = map(float, sys.argv[1:5]) if len(sys.argv) > 4 else (-0.7438077675, -0.4757913441, -13.0801888007, -12.5605862267)
u, V0, ax = e24 - e44, e44 + e22 - 2 * e24, abs(X); r1, r2 = np.hypot(u, 8 ** .5 * ax), np.hypot(u + V0, 8 ** .5 * ax)
E = [0, (3 * u - r1) / 2, (5 * u + V0 - r2) / 2, 4 * u + 2 * V0]; dm = -.5 * (abs(u) / r1 + (u + V0) / r2); de = (1 - dm) / 2; al = (de / (2 * abs(dm))) ** .5
pm, pe = ((1 - u / r1) / 2) ** .5, ((1 + u / r1) / 4) ** .5; f13, f12 = ((1 + (u + V0) / r2) / 2) ** .5, ((1 - (u + V0) / r2) / 4) ** .5; re, rm = pm * f12 + pe * f13, 2 * pe * f12
b = np.array([[0, 1.], [0, 0]]); one = np.eye(2)
def op(o, k, n):
    M = np.eye(1)
    for i in range(n): M = np.kron(M, o if i == k else one)
    return M
def H(con, n):
    M = np.zeros((2 ** n,) * 2)
    for p, q, w in con:
        P, R = op(b, p, n), op(b, q, n); x, y = P.T @ P, R.T @ R; I = np.eye(2 ** n); h = P.T @ R
        M += w * (e44 * (I - x) @ (I - y) + e22 * x @ y + e24 * (x @ (I - y) + (I - x) @ y) + X * (h + h.T))
    return M
N3 = np.diag(sum(op(b.T @ b, k, 3) for k in range(3))); h3 = H([(0, 1, 1), (1, 2, 1)], 3)
for m in range(4):
    s = np.flatnonzero(N3 == m); l = np.linalg.eigvalsh(h3[np.ix_(s, s)]); print("E(%d): matrix %.8f formula %.8f   next level %s" % (m, l[0] - 2 * e44, E[m], "%.4f" % (l[1] - 2 * e44) if len(l) > 1 else "-"))
N6 = np.diag(sum(op(b.T @ b, k, 6) for k in range(6))); inn = H([(0, 1, 1), (1, 2, 1), (3, 4, 1), (4, 5, 1)], 6); eps = 1e-5
for name, a in (("alpha_*", al), ("0.99", .99), ("0", 0.), ("2 alpha_*", 2 * al)):
    T = inn + eps * H([(0, 3, 1), (1, 3, a * a), (0, 4, a * a)], 6); d = {}
    for n, k in ((2, 1), (3, 2), (4, 1)):
        s = np.flatnonzero(N6 == n); d[n] = (np.linalg.eigvalsh(T[np.ix_(s, s)])[:k] - np.linalg.eigvalsh(inn[np.ix_(s, s)])[:k]) / eps
    V, J = d[2][0] + d[4][0] - d[3].sum(), (d[3][1] - d[3][0]) / 2
    print("ratio %-10s V' brute force %+.4f formula %+.4f   J' brute force %.4f formula %.4f" % (name, V, V0 * de * (de + 2 * a * a * dm), J, ax * re * (re + 2 * a * a * rm)))
    assert abs(V - V0 * de * (de + 2 * a * a * dm)) < 5e-3 and abs(J - ax * re * (re + 2 * a * a * rm)) < 5e-3
print("RESULT SIX PLAQUETTES OK")
