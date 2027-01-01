"""All numbers of the tables: proved minimum volume fraction, field at which the minimum can no longer carry its current,
reversible moment to be measured.  Readings of published values are typed in below."""
import numpy as np
Phi0 = 2.067834e-15; mu0 = 4e-7 * np.pi
def Ndisc(d, h): q = 4 / (3 * np.pi) + 2 / (3 * np.pi) * np.tanh(1.27 * h / d * np.log(1 + d / h)); return 1 - 1 / (1 + q * d / h)   # Brandt's formula as quoted in 2602.23240
def fmin(fi, R, lam): return 4 * lam**2 / R**2 * fi / (1 - fi)
data = (('La3Ni2O7 2404.11369', .627, 180, 20), ('La3Ni2O7 2404.11369, run 2', .421, 180, 20), ('La2SmNi2O7 in 2602.23240', .621, 180, 20), ('La4Ni3O10 2311.07353', .86, 160, 22), ('Pr4Ni3O10 in 2603.08302', .85, 210, 25))
print('A. proved minimum of the volume fraction, per cent, for lambda = .15 .5 2 micrometres; rim layer (nm) at .5; field H* (Oe) for xi = 2 and 2.6 nm')
for name, fi, d, h in data:
    R = d / 2; N = Ndisc(d, h); Hs = [2 * Phi0 / (3 * np.sqrt(3) * np.pi * xi * R * 1e-6) * (1 - N * fi) / (1 - fi) * 1e4 for xi in (2e-9, 2.6e-9)]
    print('   %-28s N %.3f  ' % (name, N), ' '.join('%.2g' % (100 * fmin(fi, R, l)) for l in (.15, .5, 2)), '  rim %.0f nm  H* %.0f %.0f Oe' % (fmin(fi, R, .5) * R / 2 * 1e3, *Hs))
m, mD, H = 5e-10, 2.195e-9, 795.77; VH = np.pi * 90e-6**2 * 20e-6 * H
print('   one measurement, two ratios: m/m_D = .228 gives %.3g per cent at .5 micrometre (from the moments alone)' % (100 * 4 * (.5 / 90)**2 / (VH / (.228 * mD) - VH / mD)))
print('   wholly superconducting long cylinder, R = 90, lambda = .5: f_i = %.4f, its screening proves %.2f per cent' % ((lambda s: (s, 100 * fmin(s, 90, .5)))(1 - 2 * .5 / 90 * (1 - .5 / 180))))
for name, fi, d, h, Nq in (('La4Ni3O10', .86, 160, 22, .82), ('La2SmNi2O7', .621, 180, 20, .849)):   # f_i was computed with the factor Nq of the authors: last sentence of Theorem 1
    e = 1 / fi - 1 + Ndisc(d, h) - Nq; Hs = [2 * Phi0 / (3 * np.sqrt(3) * np.pi * xi * d / 2 * 1e-6) * (1 / fi - Nq) / e * 1e4 for xi in (2e-9, 2.6e-9, 3.3e-9)]
    print('   %s with N = %.3f of the authors and %.3f of a disc: %.3f per cent at .5 micrometre; H* %.0f %.0f %.0f Oe for xi = 2, 2.6, 3.3 nm' % (name, Nq, Ndisc(d, h), 100 * 4 * (.5 / (d / 2))**2 / e, *Hs))
print('B. mean moment over 0..100 Oe, in emu, that proves the whole volume of a disc 180 x 20 micrometres (half of it proves half the volume)')
V = np.pi * 90e-6**2 * 20e-6; xi0 = 2e-9; B = .01
for lam0 in (.15, .5, 2):
    out = []
    for t in (0, .8, .9, .95):
        H1 = Phi0 / (4 * np.pi * mu0 * (lam0 * 1e-6)**2) * (1 - t**4); Bc2 = Phi0 / (2 * np.pi * xi0**2) * (1 - t * t) / (1 + t * t); b = B / Bc2
        out.append('T/Tc %.2f: %.1e' % (t, .5 * H1 * (np.log(1 / b) + .41 + 3 * b) * V * 1e3))
    print('   lambda(0) %.2f: ' % lam0 + '  '.join(out))
cap = .5 * V * (B / mu0) / (1 - Ndisc(180, 20)) * 1e3; H1 = Phi0 / (4 * np.pi * mu0 * .15e-6**2); b = B * 2 * np.pi * xi0**2 / Phi0
print('   perfect diamagnet, mean over 0..100 Oe: %.2e emu; divided by the entry for .15, T/Tc = 0: %.3f' % (cap, cap / (.5 * H1 * (np.log(1 / b) + .41 + 3 * b) * V * 1e3)))
print('   for comparison, moments read: 2.77e-6 emu (Pr4Ni3O10, 20 Oe, 2603.08302); .228 x 2.195e-6 = %.1e emu (La2SmNi2O7, 10 Oe, 2602.23240)' % (.228 * 2.195e-6))
H1 = Phi0 / (4 * np.pi * mu0 * .25e-12) * mu0 * 1e4; print('   H1 at lambda = .5: %.2f Oe; Hc2 at xi = 2 nm: %.0f T' % (H1, Phi0 / (2 * np.pi * xi0**2)))
