# Figure of alpha(n) from the table written by `collapse_family.py glue` and the PIECE lines of program 2.  usage: make_family_figure.py table log out.pdf
import sys, json
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
T = np.loadtxt(sys.argv[1])
P = sorted((json.loads(l[6:]) for l in open(sys.argv[2]) if l.startswith('PIECE ')), key=lambda o: o['j'])
plt.rcParams.update({'font.size': 9, 'font.family': 'serif', 'mathtext.fontset': 'cm'})
fig, ax = plt.subplots(1, 2, figsize=(6.4, 2.8))
a = ax[0]
for o in P: a.fill_between([float(v) for v in o['n']], *[[float(v)] * 2 for v in o['al']], color='0.6', lw=0, label='enclosure on each piece' if o['j'] == 0 else None)
a.plot(T[:, 0], (T[:, 1] + T[:, 2]) / 2, 'k-', lw=0.8, label=r'$\alpha(n)$')
a.plot([4, 3, 2, 1, 0.3], [2.192, 2.195, 2.199, 2.204, 2.207], 'o', mfc='none', color='k', ms=4, label='time-dependent runs')
a.plot([0, 4], [2.208, 2.190], 'x', color='k', ms=5, label='earlier values')
a.set_xlabel(r'$n$')
a.set_ylabel(r'$\alpha$')
a.legend(frameon=False, fontsize=7)
a.set_title('(a) the exponent', fontsize=9)
b = ax[1]
for o in P: b.fill_between([float(v) for v in o['n']], *[[float(v) * 1000] * 2 for v in o['slope']], color='0.4', lw=0)
b.set_ylim(-6, 0)
b.set_xlabel(r'$n$')
b.set_ylabel(r'$10^3\,\Delta\alpha/\Delta n$')
b.set_title('(b) difference quotients (enclosures)', fontsize=9)
fig.tight_layout()
fig.savefig(sys.argv[3], metadata={'CreationDate': None})
