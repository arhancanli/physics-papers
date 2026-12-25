# Smallest eigenvalue of the interaction matrix W(k) of the honeycomb lattice (floating point, 360 x 360 cells). Shells 0 to 3: partially
# screened values 9.3, 5.5, 4.1, 3.6 eV for graphene from T. O. Wehling et al., Phys. Rev. Lett. 106, 236805 (2011), Table I.
# The continuation beyond the third shell is not from their table: (a) Coulomb tail with a constant; (b) their film formula (3).
import numpy as np
E2, A, L = 14.3996, 1.426, 360                          # e^2 in eV Angstrom, bond length in Angstrom, cells per side
i = (np.arange(L) + L // 2) % L - L // 2; X, Y = np.meshgrid(i, i, indexing='ij'); px, py = np.sqrt(3) * (X + Y / 2), 1.5 * Y
r_same, r_other = np.hypot(px, py), np.hypot(px, py + 1.)
def film(r, d=2.8, e1=2.4):
    q = (e1 - 1) / (e1 + 1); return E2 / e1 * (1 / r + 2 * sum(q ** n / np.sqrt(r * r + (n * d) ** 2) for n in range(1, 40)))
def smallest(shells, tail=None, plane=20.):
    def W(r):
        out = np.zeros_like(r); rr = np.where(r > 0, A * r, 1.)
        if tail is not None:
            far = 1. if tail == 'film' else tail; out = (film(rr) if tail == 'film' else E2 / far / rr) - E2 / far / np.sqrt(rr ** 2 + 4 * plane ** 2)
        for r0, v in shells: out[abs(r - r0) < 1e-6] = v - (0 if tail is None else E2 / (1. if tail == 'film' else tail) / np.sqrt((A * r0) ** 2 + 4 * plane ** 2))
        return out
    a, b = np.fft.fft2(W(r_same)).real, np.abs(np.fft.fft2(W(r_other))); return (a - b).min()
S = list(zip((0, 1, np.sqrt(3), 2), (9.3, 5.5, 4.1, 3.6)))
for k in range(1, 5): print('cut after shell %d: %.2f eV' % (k - 1, smallest(S[:k])))
out = []
for plane in (5., 20., 100.):
    for tail in (E2 / (3.6 * 2 * A), 'film'): v = smallest(S, tail, plane); out.append(v); print('four shells, tail %s, metal plane at %.0f Angstrom: %.2f eV' % ('film formula' if tail == 'film' else '14.4 eV A / (%.2f r)' % tail, plane, v))
print('RESULT ok' if min(out) > 0 else 'RESULT the matrix is not positive')
