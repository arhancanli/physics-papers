# (1) Proposition 1: two electrons, two orbitals per site, plaquette; magnetic glue J (t_x s)^2 against phonon glue K (t_x)^2.  The quarter turn (which swaps the orbitals) changes sign at K = 3J.
# (2) Theorem 2, extra term: with an attraction -sum_x a_x n_x^2 the inequality holds with 2/sum(1/a_x) added.  Control: 2.5 times that term must fail for a single cell.
import numpy as np, sys
from minors import G, d, peak
rng = np.random.default_rng(7); tx = np.array([[0, 1], [1, 0.]]); s = [tx, np.array([[0, -1j], [1j, 0]]), np.diag([1., -1])]; isy = np.array([[0, 1.], [-1, 0]]); ok = True
turn = np.roll(np.eye(4), 1, axis=0); u = np.kron(np.kron(turn, tx), np.eye(2)); g = G(u, 2); e4 = np.eye(4)
for trial in range(3):
    a, b, c = rng.uniform(-1, 1, 3) * (1, 1, .5)                      # orbital x hops by a along x and b along y, orbital y the other way round, both by c across the diagonal
    hx, hy = np.zeros((4, 4)), np.zeros((4, 4))
    for i in range(4): j = (i + 1) % 4; hx[i, j] = hx[j, i] = a if i % 2 == 0 else b; hy[i, j] = hy[j, i] = b if i % 2 == 0 else a; hx[i, (i + 2) % 4] = hy[i, (i + 2) % 4] = c
    h = np.kron(np.kron(hx, np.diag([1, 0])) + np.kron(hy, np.diag([0, 1])), np.eye(2)); assert np.allclose(u @ h @ u.T, h); H0 = d(h, 2); D = len(H0)
    m2 = [sum(np.linalg.matrix_power(d(np.kron(np.kron(np.diag(e4[x]), tx), A), 2), 2) for x in range(4)) for A in s]; p2 = sum(np.linalg.matrix_power(d(np.kron(np.kron(np.diag(e4[x]), tx), np.eye(2)), 2), 2) for x in range(4))
    out = []
    for J in (.3, 2.):
        for k in (0, 2, 2.9, 3.1, 5):
            H = H0 - J * sum(m2) - k * J * p2; e = {r: np.linalg.eigvalsh(H + 500 * (np.eye(D) - r * g) @ (np.eye(D) - r * g).conj().T)[0] for r in (1, -1)}; good = (e[-1] < e[1]) == (k < 3); ok &= good; out.append('%s%+.4f' % ('' if good else 'WRONG ', e[-1] - e[1]))
    print('two electrons, hopping %5.2f %5.2f %5.2f: E(r=-1) - E(r=+1) at K/J = 0, 2, 2.9, 3.1, 5 | J=.3:' % (a, b, c), *out[:5], '| J=2:', *out[5:], flush=True)
def level(L, ax, h, E, N): return np.linalg.eigvalsh(d(h, N) - .2 * d(E, N) @ d(E, N) - sum(ax[x] * np.linalg.matrix_power(d(np.kron(np.diag(np.eye(L)[x]), np.eye(2)), N), 2) for x in range(L)))[0]
low = 9.
for trial in range(30):
    L = 3; w = np.kron(np.eye(L), isy); ev = lambda A: (A + w @ A.conj() @ w.T) / 2; rh = lambda: (lambda A: A + A.conj().T)(rng.normal(size=(6, 6)) + 1j * rng.normal(size=(6, 6)))
    ax = rng.uniform(.5, 4, L); h, E = ev(rh()) * rng.choice([.01, .3]), ev(rh()) * .3; e = [0.] + [level(L, ax, h, E, N) for N in range(1, 7)]; extra = 2 / sum(1 / ax); low = min([low] + [2 * e[N + 1] - e[N] - e[N + 2] - extra for N in (0, 2, 4)])
e = [0.] + [level(1, [1.], np.zeros((2, 2)), np.zeros((2, 2)), N) for N in (1, 2)]; ctrl = 2 * e[1] - e[0] - e[2] - 2.5 * 2
print('Theorem 2 with the extra term: 90 inequalities, smallest slack %.4f; control (one cell, 2.5 times the term): %.2f, must be negative' % (low, ctrl)); ok &= low > -1e-9 and ctrl < 0
print('ALL AS EXPECTED' if ok else 'NOT AS EXPECTED', '|', peak()); sys.exit(0 if ok else 1)
