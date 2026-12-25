# Table 1, method B: Fock space by bit masks; Theta(X) = V conj(X) V^+ with an explicit unitary matrix V built from the images of
# the occupation number states. Written separately from parity_substitution.py; prints the same lines.
import numpy as np, scipy.sparse as sp, itertools
rng = np.random.default_rng(7)
def fock(n):
    N = 1 << n; out = []
    for k in range(n):
        s = np.arange(N); s = s[(s >> k) & 1 == 1]
        sign = np.array([(-1.) ** bin(x & ((1 << k) - 1)).count('1') for x in s])
        out.append(sp.csr_matrix((sign, (s ^ (1 << k), s)), shape=(N, N), dtype=complex))
    return out
dg = lambda a: a.conj().T
def antiunitary(new_creators, vacuum):
    n = len(new_creators); vecs = {0: sp.csc_matrix(vacuum.reshape(-1, 1))}
    for S in range(1, 1 << n):
        k = (S & -S).bit_length() - 1; vecs[S] = new_creators[k] @ vecs[S & (S - 1)]
    return sp.hstack([vecs[S] for S in range(1 << n)], format='csr')
small = lambda m: abs(m).max() < 1e-10
def parity(V, X, antilinear=True):
    Y = V @ (X.conj() if antilinear else X) @ dg(V); return 'even' if small(Y - X) else 'odd' if small(Y + X) else 'mixed'
def table(name, L, bonds, U, W, t, mu, image, full, ring_sums=False):
    f = fock(2 * L); c = {(x, s): f[x + L * s] for x in range(L) for s in (0, 1)}; n = {k: dg(v) @ v for k, v in c.items()}; I = sp.identity(1 << (2 * L), format='csr')
    H = 0 * I
    for b in bonds:
        x, y = b
        for s in (0, 1): h = t[b] * dg(c[x, s]) @ c[y, s]; H = H + h + dg(h)
        H = H + W[b] * (n[x, 0] + n[x, 1] - I) @ (n[y, 0] + n[y, 1] - I)
    for x in range(L): H = H + U * (n[x, 0] - .5 * I) @ (n[x, 1] - .5 * I) - mu[x] * (n[x, 0] + n[x, 1])
    vacuum = np.zeros(1 << (2 * L), complex); vacuum[-1 if full else 0] = 1
    V = antiunitary([dg(image(c, x, s)) for s in (0, 1) for x in range(L)], vacuum)
    assert small(V @ dg(V) - I) and small(V @ c[1, 0].conj() @ dg(V) - image(c, 1, 0))
    cur = lambda x, y, s: 1j * (dg(c[x, s]) @ c[y, s] - dg(c[y, s]) @ c[x, s])
    def S(x):
        p = dg(c[x, 0]) @ c[x, 1]; return .5 * (p + dg(p)), (p - dg(p)) / 2j, .5 * (n[x, 0] - n[x, 1])
    eps = [(0, 1, 2, 1), (1, 2, 0, 1), (2, 0, 1, 1), (0, 2, 1, -1), (2, 1, 0, -1), (1, 0, 2, -1)]; s0, s1, s2 = S(0), S(1), S(2)
    D01, D23 = [c[x, 0] @ c[y, 1] - c[x, 1] @ c[y, 0] for x, y in ((0, 1), (2, 3))]; e = lambda s: dg(c[0, s]) @ c[1, s]
    O = [('hamiltonian', H), ('haldane_mass', cur(0, 2, 0) + cur(0, 2, 1)), ('spin_hall_mass', cur(0, 2, 0) - cur(0, 2, 1)), ('neighbour_charge_current', cur(0, 1, 0) + cur(0, 1, 1)),
         ('neighbour_spin_current', cur(0, 1, 0) - cur(0, 1, 1)), ('charge_order', n[0, 0] + n[0, 1] - I), ('S3', s0[2]), ('scalar_chirality', sum(q * s0[i] @ s1[j] @ s2[k] for i, j, k, q in eps)),
         ('S_cross_S_3', s0[0] @ s1[1] - s0[1] @ s1[0]), ('pair_chirality', 1j * (dg(D01) @ D23 - dg(D23) @ D01)), ('neighbour_bond_energy', e(0) + dg(e(0)) + e(1) + dg(e(1)))]
    if ring_sums:
        J = lambda x, y: cur(x, y % L, 0) + cur(x, y % L, 1); rho = [n[x, 0] + n[x, 1] - I for x in range(L)]
        O = [O[0], ('current_on_the_crossing_bond', J(0, 1)), ('ring_current', sum(J(x, x + 1) for x in range(L))), ('haldane_mass_sum', sum(J(x, x + 2) for x in range(L))),
             ('charge_sum', sum(rho)), ('staggered_charge_sum', sum((1, -1)[x % 2] * rho[x] for x in range(L)))]
    for k, X in O: print(name, k, parity(V, X))
full4 = list(itertools.combinations(range(4), 2)); r6 = [(i, i + 1) for i in range(5)] + [(0, 5)]; val = lambda b, v: {q: v for q in b}
table('attraction', 4, full4, -2.3, val(full4, -.2), {b: rng.normal() for b in full4}, rng.normal(size=4), lambda c, x, s: c[x, 1 - s], False)
table('repulsion', 6, r6, 3.1, val(r6, .6), {b: rng.normal() for b in r6}, np.zeros(6), lambda c, x, s: (-1) ** x * dg(c[x, 1 - s]), True)
table('mirror', 6, r6, 3.1, val(r6, .6), val(r6, -1.), np.zeros(6), lambda c, x, s: (1j if x % 2 == 0 else -1j) * dg(c[(1 - x) % 6, s]), True, True)
f = fock(6); I = sp.identity(64, format='csr'); q = [dg(z) @ z - .5 * I for z in f]; cur = lambda x, y: 1j * (dg(f[x]) @ f[y] - dg(f[y]) @ f[x]); hop = lambda x, y: dg(f[x]) @ f[y] + dg(f[y]) @ f[x]
empty = np.zeros(64, complex); empty[0] = 1; filled = np.zeros(64, complex); filled[-1] = 1
VT = antiunitary([1j * dg(z) for z in f], empty); VC = antiunitary([(-1) ** x * f[x] for x in range(6)], filled)   # the matrices of c are real, so VC also gives the linear map
O = [('hamiltonian', sum(-hop(x, y) + 1.3 * q[x] @ q[y] for x, y in r6)), ('haldane_mass', cur(0, 2)), ('neighbour_charge_current', cur(0, 1)), ('charge_order', q[0]), ('product_of_two_currents', cur(0, 1) @ cur(2, 3)), ('neighbour_bond_energy', hop(0, 1))]
for k, X in O: print('spinless', k, parity(VT, X), 'in_algebra' if parity(VC, X, False) == 'even' else 'not_in_algebra')
