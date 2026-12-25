# draws figure.pdf from oscillator.csv, anharmonic.csv, two_electrons.csv.   usage: figure.py LOGDIR OUTPUT.pdf
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss; guard()
import numpy as np, matplotlib; matplotlib.use('pdf'); import matplotlib.pyplot as plt
D = sys.argv[1]; rd = lambda n: np.loadtxt(os.path.join(D, n), delimiter=',', skiprows=1)
o, a, t = rd('oscillator.csv'), rd('anharmonic.csv'), rd('two_electrons.csv')
plt.rcParams.update({'font.size': 9, 'font.family': 'serif', 'mathtext.fontset': 'cm'})
f, (p, q) = plt.subplots(1, 2, figsize=(7.4, 3.1))
x = np.geomspace(0.008, 1.3, 50); p.loglog(x, x**4, 'k-', lw=0.9, label='law $x^4$ (free atom)'); p.axhline(1, color='k', ls='--', lw=0.9, label='free electrons (Thomson)')
col = {0.1: '#1f6fb4', 0.6: '#c4481c', 2.0: '#2a8a4a', 0.3: '#8a5ab0'}
for g, m in ((0.6, 'o'), (2.0, 'o')):
    s = o[np.isclose(o[:, 0], g)]; X = s[:, 1]; p.loglog(X, s[:, 2]*X**4, m, ms=4, mfc='none', color=col[g], label='oscillator, $g=%g$' % g)
for g in (0.1, 0.6):
    s = a[np.isclose(a[:, 0], g)]; X = s[:, 1]*np.sqrt(s[:, 4]/2); p.loglog(X, (s[:, 1]**2*s[:, 2]*s[:, 3]/2)**2, 's', ms=3.2, color=col[g], label='anharmonic, $g=%g$' % g)
X = t[:, 0]*np.sqrt(t[:, 2]/4); p.loglog(X, (t[:, 1]/4)**2, '^', ms=4.5, mfc='none', color='k', label='two electrons, 2nd order')
p.set_xlabel(r'$x=\omega\,(M(0)/2N)^{1/2}$'); p.set_ylabel(r'$\sigma/\sigma_{\rm Thomson}$'); p.legend(fontsize=6.3, loc='lower right', frameon=False); p.set_xlim(0.008, 1.3); p.set_ylim(1e-9, 6)
for g in (0.1, 0.6, 2.0):
    s = o[np.isclose(o[:, 0], g)]; q.semilogx(s[:, 1], s[:, 2], 'o-', ms=3.2, mfc='none', lw=0.8, color=col[g], label='oscillator, $g=%g$' % g)
for g in (0.1, 0.3, 0.6):
    s = a[np.isclose(a[:, 0], g)]; q.semilogx(s[:, 1]*np.sqrt(s[:, 4]/2), (s[:, 2]*s[:, 3]/s[:, 4])**2, 's--', ms=3, lw=0.8, color=col[g], label='anharmonic, $g=%g$' % g)
q.axhline(1, color='k', lw=0.7); q.set_xlim(0.008, 0.25); q.set_ylim(0.8, 1.4); q.set_xlabel(r'$x=\omega\,(M(0)/2N)^{1/2}$'); q.set_ylabel(r'$\sigma/(\sigma_{\rm Thomson}\,x^4)$'); q.legend(fontsize=6.5, frameon=False, loc='upper left')
f.tight_layout(); f.savefig(sys.argv[2], metadata={'CreationDate': None}); print('figure written, %.0f MB' % rss())
