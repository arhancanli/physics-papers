# Draws figure.pdf from logs/a2_dynamics.log, logs/a3_formula.log and logs/lines.csv.   usage: figure.py [folder of the logs] [output]
import os, re, sys
import numpy as np, matplotlib
matplotlib.use('Agg'); import matplotlib.pyplot as plt
D = os.path.dirname(os.path.abspath(__file__)); L = sys.argv[1] if len(sys.argv) > 1 else os.path.join(D, 'logs'); out = sys.argv[2] if len(sys.argv) > 2 else os.path.join(D, '..', 'figure.pdf')
f = np.array([[float(a), float(b)] for a, b in re.findall(r'E-I = (\S+)\s+P_1 = (\S+)', open(L+'/a3_formula.log').read())]); f = f[np.argsort(f[:, 0])]
t = open(L+'/a2_dynamics.log').read(); d = np.array([[float(x) for x in r] for r in re.findall(r'E-I = (\S+)\s+g = (\S+)\s+P_out/g\^2 = (\S+)', t)]); d = d[d[:, 1] == 0.02]
pos = [float(x) for x in re.findall(r'\(\S+, \S+, (\S+)\)', t.strip().split('lines (')[-1])]
s = np.loadtxt(L+'/lines.csv', delimiter=',')
plt.rcParams.update({'font.size': 9, 'font.family': 'serif', 'mathtext.fontset': 'cm'})
fig, ax = plt.subplots(1, 2, figsize=(7.0, 2.9))
ax[0].plot(f[:, 0], f[:, 1], 'k-', lw=1, label='golden rule $P_1$'); ax[0].plot(d[:, 0], d[:, 2], 'o', ms=4.5, mfc='none', color='C3', label='motion with the field, $g=0.02$')
ax[0].plot([0, 0], [0, 50], color='0.6', lw=0.8, ls='--'); ax[0].text(-0.04, 48, 'threshold', rotation=90, ha='right', va='top', color='0.4', fontsize=8)
ax[0].set_xlabel('photon energy minus ionisation energy'); ax[0].set_ylabel('probability$\\,/\\,g^2$'); ax[0].legend(frameon=False, fontsize=8, loc='upper right'); ax[0].set_xlim(-0.65, 2.05); ax[0].set_ylim(-2, 64)
name = ['ground state', 'excited state 1', 'excited state 2']; ls = ['-', '-.', ':']
for k in range(3):
    m = s[:, 0] == k; ax[1].semilogy(s[m, 1], np.maximum(s[m, 2], 1e-9), color='C%d' % k, lw=1.2, ls=ls[k], label='ion: '+name[k]); ax[1].plot([pos[k]]*2, [1e-3, 25], color='C%d' % k, lw=0.8, ls='--')
ax[1].set_xlim(0, 2.5); ax[1].set_ylim(1e-3, 3e3); ax[1].set_xlabel('energy of the free electron'); ax[1].set_ylabel('density$\\,/\\,g^2$'); ax[1].legend(frameon=False, fontsize=8, loc='upper left')
fig.tight_layout(); fig.savefig(out, metadata={'Creator': None, 'Producer': None, 'CreationDate': None}); print('RESULT figure written')
