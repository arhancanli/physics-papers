# Repulsive Hubbard clusters, hopping -1: energy of the sector (spin 0, all symmetries trivial) above the lowest level.  0 = same pattern as the class.
# At two electrons the sector is lowest, so the class would need 0 at every even N.  Control: U = -4 (inside the class) must give 0 everywhere.
import numpy as np, itertools, sys
from minors import G, d, peak
ring = lambda L: [(i, (i + 1) % L) for i in range(L)]; rots = lambda L: [tuple((i + k) % L for i in range(L)) for k in range(L)]
CL = {'triangle': (3, ring(3), rots(3)), 'plaquette': (4, ring(4), rots(4)), 'ring of 5': (5, ring(5), rots(5)), 'tetrahedron': (4, list(itertools.combinations(range(4), 2)), list(itertools.permutations(range(4))))}
s = [np.array([[0, 1], [1, 0]]) / 2, np.array([[0, -1j], [1j, 0]]) / 2, np.diag([.5, -.5])]; Us = (1, 4, 12, -4); ok = True; viol = {}
for name, (L, bonds, grp) in CL.items():
    T = np.zeros((L, L))
    for a, b in bonds: T[a, b] = T[b, a] = -1
    for N in range(2, 2 * L, 2):
        K = d(np.kron(T, np.eye(2)), N); D = len(K); W = np.zeros((D, D), complex); S2 = sum(d(np.kron(np.eye(L), x), N) @ d(np.kron(np.eye(L), x), N) for x in s)
        for x in range(L): n = d(np.kron(np.diag(np.eye(L)[x]), np.eye(2)), N); W += (n @ n - n) / 2
        P = sum(G(np.kron(np.eye(L)[:, list(p)], np.eye(2)), N) for p in grp) / len(grp); assert np.allclose(P @ P, P); row = []; qn = []
        for U in Us:
            H = K + U * W; e, v = np.linalg.eigh(H); k0 = (e < e[0] + 1e-7).sum()
            row.append(np.linalg.eigvalsh(P @ H @ P + 1e3 * (np.eye(D) - P) + 1e2 * S2)[0] - e[0]); g = G(np.kron(np.eye(L)[:, list(grp[1])], np.eye(2)), N)
            qn.append('%dx%s' % (k0, '%+.0f' % (v[:, 0].conj() @ g @ v[:, 0]).real if k0 == 1 else 'deg'))
        viol[name, N] = max(row[:3]) > 1e-6; ok &= abs(row[3]) < 1e-7
        print('%-12s N=%d ' % (name, N) + ' '.join('%9.5f' % abs(x) for x in row) + ('  VIOLATES ' if viol[name, N] else '           ') + 'level at U=1,4,12,-4: ' + ' '.join(qn), flush=True)
ok &= not viol['plaquette', 2] and viol['plaquette', 4] and not viol['plaquette', 6]
print('ALL AS EXPECTED' if ok else 'NOT AS EXPECTED', '|', peak()); sys.exit(0 if ok else 1)
