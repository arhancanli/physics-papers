# Plaquette, 4 electrons, one Holstein phonon per site (energy Om, coupling lam (b+b*) n) and a repulsion U n_up n_down: where does the quarter turn change from +1 to -1?
# Phonon attraction g = 2 lam^2/Om.  The uniform phonon sees only N and is removed; the other three modes keep M quanta each.  U_c is where the lowest levels with r = +1 and r = -1 cross.
import numpy as np, scipy.sparse as sp, itertools, sys
from scipy.sparse.linalg import eigsh
from scipy.optimize import brentq
from minors import G, d, peak
T = -np.array([[0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 1, 0.]]); turn = np.roll(np.eye(4), 1, axis=0)       # site x -> x+1
pairs = list(itertools.combinations(range(4), 2)); I6 = np.eye(6); hop = np.real(np.kron(d(T, 2), I6) + np.kron(I6, d(T, 2)))
occ = np.array([[(x in a) + (x in b) for x in range(4)] for a in pairs for b in pairs], float); dbl = np.array([len(set(a) & set(b)) for a in pairs for b in pairs], float)
Re = np.real(np.kron(G(turn, 2), G(turn, 2))); modes = np.array([[1, 1, -1, -1], [1, -1, -1, 1], [1, -1, 1, -1]]) / 2.
m2 = modes @ turn.T                                                   # where the turn sends the displacement patterns
def system(M):
    b = sp.diags(np.sqrt(np.arange(1, M)), 1); one = sp.eye(M); k3 = lambda a: sp.kron(sp.kron(a[0], a[1]), a[2])
    X = [k3([(b + b.T) if i == j else one for j in range(3)]) for i in range(3)]; num = sum(k3([sp.diags(np.arange(M) * 1.) if i == j else one for j in range(3)]) for i in range(3))
    to = np.array([[round(float(v @ u)) for u in modes] for v in m2])     # to[i, j] = +-1 if the turn sends mode i to +- mode j
    r, s = [], []
    for n in itertools.product(range(M), repeat=3):
        q = [0, 0, 0]; sg = 1
        for i in range(3): j = int(np.argmax(abs(to[i]))); q[j] = n[i]; sg *= to[i, j] ** n[i]
        r.append((q[0] * M + q[1]) * M + q[2]); s.append(sg)
    Rb = sp.csr_matrix((s, (r, range(M ** 3))), shape=(M ** 3,) * 2); D = M ** 3
    K = sp.kron(sp.eye(D), sp.csr_matrix(hop)); Xn = sum(sp.kron(X[i], sp.diags(occ @ modes[i])) for i in range(3)); Nb = sp.kron(num, sp.eye(36)); Ud = sp.kron(sp.eye(D), sp.diags(dbl))
    return [A.tocsr() for A in (K, Xn, Nb, Ud, sp.kron(Rb, sp.csr_matrix(Re)))]
def threshold(g, Om, S):
    K, Xn, Nb, Ud, R = S; A = K + np.sqrt(g * Om / 2) * Xn + Om * Nb; n = A.shape[0]; rng = np.random.default_rng(1); v = {}
    assert abs(R @ A - A @ R).max() < 1e-10
    one = sp.eye(n, format='csr'); R2 = R @ R; push = {t: 40 * (one - (one + t * R + R2 + t * (R2 @ R)) / 4) for t in (1, -1)}      # lifts everything outside the sector r = t
    def low(U, t):
        e, w = eigsh(A + U * Ud + push[t], k=2, which='SA', v0=v.get(t, rng.normal(size=n)), tol=1e-11, ncv=30); o = np.argmin(e); v[t] = w[:, o] + 1e-3 * rng.normal(size=n) / np.sqrt(n); return e[o]
    f = lambda U: low(U, 1) - low(U, -1); a, b = .8 * g, 1.2 * g; fa, fb = f(a), f(b)
    if not fa < 0 < fb: print('at .8 g and 1.2 g:', fa, fb); return None
    return brentq(f, a, b, xtol=1e-4 * g) / g
ok = True
for g, Om, Ms in [(.4, 1, (7, 10)), (2, 1, (9, 12)), (2, 8, (8, 11)), (4, 8, (9, 12)), (4, 2, (9, 11))]:
    r = [threshold(g, Om, system(M)) for M in Ms]; ok &= None not in r and abs(r[0] - r[1]) < .004 and .8 < r[1] < 1.1
    print('g=%.1f Om=%g: U_c/g = ' % (g, Om) + ' and '.join('%.4f' % x if x else 'no change of sign between .8 and 1.2' for x in r), 'with %d and %d states per mode |' % Ms, peak(), flush=True)
print('ALL AS EXPECTED' if ok else 'NOT AS EXPECTED', '|', peak()); sys.exit(0 if ok else 1)
