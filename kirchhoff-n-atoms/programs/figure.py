"""Draws the figure of the paper: figure.py CSV PDF.  The symbols are the numbers that a1_spectrum.py wrote into the CSV file (motion in time); the curves are the formulas."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import a1_spectrum as a
import matplotlib; matplotlib.use('pdf')
import matplotlib.pyplot as plt
plt.rcParams.update({'font.family': 'serif', 'font.size': 9, 'mathtext.fontset': 'cm', 'pdf.fonttype': 42})
d = np.loadtxt(sys.argv[1]); G = np.array([[0.7,0.2],[-0.3,0.6]]); beta = 2.0
v = np.linspace(0.12, 3.7, 500); S = [a.formula(G, x)[0] for x in v]; ab = np.array([1-np.sum(np.abs(s)**2, 0) for s in S]); nB = 1/np.expm1(beta*v)
fig, ax = plt.subplots(1, 2, figsize=(6.6, 2.9)); col = ('#1f4e9c', '#b5452c')
for j in (0, 1):
    e = d[d[:,0] == j+1]
    ax[0].plot(v, ab[:,j], color=col[j], lw=1.1, label='channel %d' % (j+1)); ax[0].plot(e[:,1], e[:,2], 'o', color=col[j], ms=3.2, mfc='none', mew=.8)
    ax[1].semilogy(v, ab[:,j]*nB, color=col[j], lw=1.1); ax[1].semilogy(e[:,1], e[:,3], 'o', color=col[j], ms=4.4, mfc='none', mew=.8); ax[1].semilogy(e[:,1], e[:,4], 'x', color=col[j], ms=3, mew=.8)
ax[1].semilogy(v, nB, 'k--', lw=1, label=r"Planck's function $n_\beta(\nu)$")
ax[1].plot([], [], 'ko', ms=4.4, mfc='none', mew=.8, label='emitted, dark start'); ax[1].plot([], [], 'kx', ms=3, mew=.8, label='emitted, hot start'); ax[1].plot([], [], 'k-', lw=1.1, label=r'$a_j(\nu)\,n_\beta(\nu)$')
ax[0].set_ylim(0, 1); ax[0].set_ylabel(r'absorbed fraction $a_j(\nu)$'); ax[1].set_ylabel('photons per packet'); ax[1].set_ylim(3e-6, 6)
for x in ax:
    x.set_xlim(0.1, 3.7); x.set_xlabel(r'frequency $\nu$')
    for w in (1.0, 1.7): x.axvline(w, color='0.6', ls=':', lw=.8)
ax[0].legend(frameon=False, fontsize=8); ax[1].legend(frameon=False, fontsize=7.5, loc='lower left')
fig.tight_layout(); fig.savefig(sys.argv[2], metadata={'CreationDate': None, 'Creator': None, 'Producer': None}); print('RESULT done')
