"""Draws figure.pdf from the formulas and from the output of a3_constants.py.   usage: figure.py LOGDIR"""
import os, re, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard()
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from scipy.special import digamma
D = sys.argv[1]; s = open(os.path.join(D, 'a3.log')).read(); AS = 24.188843265857; EV = 27.211386245988
fig, ax = plt.subplots(1, 2, figsize=(8.6, 3.5)); e = np.linspace(8, 105, 600); k = np.sqrt(2*e/EV); t = digamma(2+1j/k).real/k**3*AS
ax[0].plot(e, t, 'C0', lw=1.6, label=r'$\tau(E)$, reference with $\ln 2kR$'); ax[0].plot(e, t+np.log(k)/k**3*AS, 'C1--', lw=1.4, label='against the classical flight')
ax[0].axvspan(24.5, 57.1, color='0.9', zorder=0); ax[0].text(40.8, 21.2, 'counted in\nTheorem 1', ha='center', fontsize=8.5); ax[0].set_xlim(8, 105); ax[0].set_ylim(0, 26); ax[0].set_xlabel('kinetic energy (eV)'); ax[0].set_ylabel('attoseconds'); ax[0].legend(fontsize=8.5, frameon=False, loc=(.4, .5)); ax[0].set_title('delay, hydrogen 1s (known formula)', fontsize=10)
p = {(float(i), float(r)): (float(a), float(b), float(c)) for i, r, a, b, c in re.findall(r'bound I8=(\S+) R=(\S+) line=(\S+) window=(\S+) rest=(\S+)', s)}; x = np.logspace(-2, 0, 200)
for i, c, l in ((1., 'C0', r'$10^8$'), (3., 'C2', r'$3\times10^8$'), (10., 'C3', r'$10^9$')):
    ax[1].loglog(x, 2e-4*i+.015*i*i*x+1e-4, c, lw=1.5); ax[1].text(.16, (2e-4*i+.015*i*i*.16+1e-4)*.36, l+r' W/cm$^2$', color=c, fontsize=8.5)
for (i, r), q in p.items(): ax[1].plot(r, sum(q), 'o', color={1.: 'C0', 10.: 'C3'}[i], ms=4)
ax[1].axhline(2.265, color='k', ls=':', lw=1.2); ax[1].text(.0108, 2.6, r'delay $\tau$ at 40.8 eV', fontsize=8.5); ax[1].set_xlim(.01, 1); ax[1].set_ylim(2e-4, 8); ax[1].set_xlabel('radius of the sphere (m)'); ax[1].set_ylabel('attoseconds'); ax[1].set_title('proved bound of the error, Theorem 1', fontsize=10)
fig.tight_layout(); fig.savefig(os.path.join(D, 'figure.pdf'), metadata={'CreationDate': None}); print('points', len(p)); check(250); print('RESULT figure done')
