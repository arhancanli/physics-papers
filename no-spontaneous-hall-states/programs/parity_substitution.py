# Table 1, method A: an antilinear automorphism is carried out by substitution of the generators c -> c' and i -> -i in the
# formula of each observable (sparse Jordan-Wigner matrices). Prints one line "case observable parity" per entry.
import numpy as np, scipy.sparse as sp
rng = np.random.default_rng(3)
def jordan_wigner(n):
    Z = sp.csr_matrix(np.diag([1., -1.])); a = sp.csr_matrix(np.array([[0, 1.], [0, 0]])); I = sp.identity(2)
    out = []
    for k in range(n):
        m = sp.identity(1)
        for j in range(n): m = sp.kron(m, Z if j < k else (a if j == k else I), format='csr')
        out.append(m.astype(complex))
    return out
D = lambda x: x.conj().T
size = lambda m: abs(m).max() if m.nnz else 0.
def classify(new, old): return 'even' if size(new - old) < 1e-10 else 'odd' if size(new + old) < 1e-10 else 'mixed'
def spinful(c, im, case):
    """observables as functions of the generators c[x, s] and of the imaginary unit im"""
    I = sp.identity(c[0, 0].shape[0], format='csr'); hop = lambda x, y, s: D(c[x, s]) @ c[y, s]; n = lambda x, s: hop(x, x, s)
    N = max(x for x, _ in c) + 1; H = 0 * I
    for (x, y), t in case['t'].items():
        for s in (0, 1): H = H + t * (hop(x, y, s) + D(hop(x, y, s)))
    for x in range(N): H = H + case['U'] * (n(x, 0) - .5 * I) @ (n(x, 1) - .5 * I) - case['mu'][x] * (n(x, 0) + n(x, 1))
    for (x, y), V in case['V'].items(): H = H + V * (n(x, 0) + n(x, 1) - I) @ (n(y, 0) + n(y, 1) - I)
    cur = lambda x, y, s: im * (hop(x, y, s) - D(hop(x, y, s)))
    def S(x):
        p = D(c[x, 0]) @ c[x, 1]; return [.5 * (p + D(p)), (p - D(p)) / (2 * im), .5 * (n(x, 0) - n(x, 1))]
    a, b, d = S(0), S(1), S(2)
    chi = a[0] @ (b[1] @ d[2] - b[2] @ d[1]) + a[1] @ (b[2] @ d[0] - b[0] @ d[2]) + a[2] @ (b[0] @ d[1] - b[1] @ d[0])
    pair = lambda x, y: c[x, 0] @ c[y, 1] - c[x, 1] @ c[y, 0]
    return {'hamiltonian': H, 'haldane_mass': cur(0, 2, 0) + cur(0, 2, 1), 'spin_hall_mass': cur(0, 2, 0) - cur(0, 2, 1),
            'neighbour_charge_current': cur(0, 1, 0) + cur(0, 1, 1), 'neighbour_spin_current': cur(0, 1, 0) - cur(0, 1, 1),
            'charge_order': n(0, 0) + n(0, 1) - I, 'S3': S(0)[2], 'scalar_chirality': chi, 'S_cross_S_3': a[0] @ b[1] - a[1] @ b[0],
            'pair_chirality': im * (D(pair(0, 1)) @ pair(2, 3) - D(pair(2, 3)) @ pair(0, 1)), 'neighbour_bond_energy': hop(0, 1, 0) + D(hop(0, 1, 0)) + hop(0, 1, 1) + D(hop(0, 1, 1))}
def sums(c, im, case):
    """hexagon: sums over the ring, for the reflection in space"""
    O = spinful(c, im, case); I = sp.identity(c[0, 0].shape[0], format='csr'); hop = lambda x, y: sum(D(c[x, s]) @ c[y % 6, s] for s in (0, 1)); cur = lambda x, y: im * (hop(x, y) - D(hop(x, y))); q = [hop(x, x) - I for x in range(6)]
    return {'hamiltonian': O['hamiltonian'], 'current_on_the_crossing_bond': cur(0, 1), 'ring_current': sum(cur(x, x + 1) for x in range(6)), 'haldane_mass_sum': sum(cur(x, x + 2) for x in range(6)),
            'charge_sum': sum(q), 'staggered_charge_sum': sum((-1) ** x * q[x] for x in range(6))}
def table(name, N, case, theta, spinful=spinful):
    f = jordan_wigner(2 * N); c = {(x, s): f[2 * x + s] for x in range(N) for s in (0, 1)}
    old, new = spinful(c, 1j, case), spinful({(x, s): theta(c, x, s) for x in range(N) for s in (0, 1)}, -1j, case)
    for k in old: print(name, k, classify(new[k], old[k]))
K4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]; ring = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)]
table('attraction', 4, dict(t={b: rng.normal() for b in K4}, U=-2.7, V={(0, 1): -.3, (1, 3): -.2}, mu=rng.normal(size=4)), lambda c, x, s: c[x, 1 - s])
table('repulsion', 6, dict(t={b: rng.normal() for b in ring}, U=2.9, V={b: .5 for b in ring}, mu=np.zeros(6)), lambda c, x, s: (-1) ** x * D(c[x, 1 - s]))
table('mirror', 6, dict(t={b: -1. for b in ring}, U=2.9, V={b: .5 for b in ring}, mu=np.zeros(6)), lambda c, x, s: (1j if x % 2 == 0 else -1j) * D(c[(1 - x) % 6, s]), sums)
# spinless electrons on the hexagon: Theta(c) = -i c, antilinear; particle-hole exchange C: c_x -> (-1)^x c_x^+, linear
def spinless(c, im):
    I = sp.identity(64, format='csr'); hop = lambda x, y: D(c[x]) @ c[y]; q = [hop(x, x) - .5 * I for x in range(6)]; cur = lambda x, y: im * (hop(x, y) - hop(y, x))
    return {'hamiltonian': sum(-hop(x, y) - hop(y, x) + 1.3 * q[x] @ q[y] for x, y in ring), 'haldane_mass': cur(0, 2), 'neighbour_charge_current': cur(0, 1), 'charge_order': q[0],
            'product_of_two_currents': cur(0, 1) @ cur(2, 3), 'neighbour_bond_energy': hop(0, 1) + hop(1, 0)}
f = jordan_wigner(6); old = spinless(f, 1j); th = spinless([-1j * q for q in f], -1j); ph = spinless([(-1) ** x * D(f[x]) for x in range(6)], 1j)
for k in old: print('spinless', k, classify(th[k], old[k]), 'in_algebra' if classify(ph[k], old[k]) == 'even' else 'not_in_algebra')
