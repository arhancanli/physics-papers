# Proposition 6.2: the lowest energy of the bond lattices at twist t against the twisted spin-1/2 Heisenberg ferromagnet with n spins up (bit strings),
# for |t| <= pi/2, and the period pi.  Uses holes.py for the electrons.  The 3x3 lattice is outside the range L >= 4 of the proposition; the estimate
# in its proof still holds there.
import sys
from holes import *
def ferromagnet(d, L, t, n):
    C = list(itertools.product(range(L), repeat=d)); ix = {c: i for i, c in enumerate(C)}; st = [b for b in range(1 << len(C)) if bin(b).count('1') == n]; pos = {b: q for q, b in enumerate(st)}; H = np.zeros((len(st),)*2, complex)
    for c in C:
        for k in range(d):
            e = list(c); e[k] = (e[k]+1) % L; i, j, f = ix[c], ix[tuple(e)], np.exp(2j*(t if k == 0 else 0)/L)
            for b in st:
                if (b >> i & 1) != (b >> j & 1): q = pos[b]; H[q, q] += 1; H[pos[b ^ 1 << i ^ 1 << j], q] -= f if b >> i & 1 else f.conjugate()
    return np.linalg.eigvalsh(H)[0]/(8*d*d)
dev = per = 0; cnt = 0
for name, L in (('chain', 4), ('chain', 5), ('chain', 6), ('square', 3)):
    ker = kernel(name); d = ker[0]; eps = 1/(2*d); M = L**d
    def low(t, n): T = np.array([t] + [0]*(d-1)); (U, _), (V, _) = site_modes(twisted(ker, L, T)), site_modes(twisted(ker, L, -T)); return levels(U, V, np.full(len(U), eps**2/2), n)[0]
    for t in (0, .7, 1.2, pi/2):
        for n in range(1, min(M//2, 3)+1): e = low(t, n); dev = max(dev, abs(e-ferromagnet(d, L, t, n))); per = max(per, abs(e-low(t+pi, n))); cnt += 1
ok = dev < 1e-9 and per < 1e-9; print(f'RESULT ferromagnet: {cnt} cases, equal energies: {dev < 1e-9}, period pi: {per < 1e-9}'); sys.exit(int(not ok))
