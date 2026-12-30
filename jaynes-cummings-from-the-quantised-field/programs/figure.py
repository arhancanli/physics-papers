"""Draws figure.pdf from the log of revival.py. usage: figure.py LOGDIR [OUTFILE]"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss; guard()
import tempfile; os.environ.setdefault('MPLCONFIGDIR', tempfile.mkdtemp())
import numpy as np, matplotlib; matplotlib.use('pdf'); import matplotlib.pyplot as plt
D = sys.argv[1]; out = sys.argv[2] if len(sys.argv) > 2 else os.path.join(D, 'figure.pdf')
c = np.array([[float(x) for x in l.split()[1:]] for l in open(os.path.join(D, 'revival.log')) if l.startswith('CURVE')]); t, P, F, K = c.T; h = .5*(1 + np.pi**2)**-.25; T1 = 10*np.pi
plt.rcParams.update({'font.size': 9, 'font.family': 'serif', 'axes.linewidth': .6}); f, (a, b) = plt.subplots(2, 1, figsize=(6.4, 4.5))
a.plot(t, P, '-', lw=.6, color='k', label='toy model, 7 levels, 3 modes', zorder=3); a.plot(t, K, '-', lw=1.4, color='tab:orange', label='continuous photon number, formula')
for s in (1, -1): a.axhline(.5 + s*h, ls=':', lw=.8, color='tab:blue', label=r'$\frac{1}{2}\pm h_1$' if s == 1 else None)
a.set_xlim(0, t[-1]); a.set_ylim(0, 1.32); a.set_yticks([0, .5, 1]); a.set_xlabel(r'$gvt$'); a.set_ylabel(r'$P_e$'); a.legend(frameon=False, fontsize=7.5, ncol=3, loc='upper right', columnspacing=1.2)
m = abs(t - T1) < 3.2; b.plot(t[m] - T1, F[m], '-', lw=1, color='tab:blue', label='revival formula'); b.plot(t[m] - T1, P[m], 'o', ms=2.4, mfc='w', mec='k', mew=.6, label='toy model'); b.plot(t[m] - T1, K[m], '-', lw=1.4, color='tab:orange', label='continuous photon number')
b.set_xlim(-3.2, 3.2); b.set_ylim(.15, .98); b.set_ylabel(r'$P_e$'); b.set_xlabel(r'$gvt-2\pi\sqrt{m}$'); b.legend(frameon=False, fontsize=7.5, ncol=3, loc='upper right', columnspacing=1.2)
f.tight_layout(); f.savefig(out, metadata={'CreationDate': None}); print('memory %.0f MB' % rss(200)); print('RESULT done')
