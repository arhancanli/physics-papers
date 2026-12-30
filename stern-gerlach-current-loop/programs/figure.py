# Draws figure.pdf from the stored logs of loop1.py (nothing is computed here except the field on the axis).  usage: python3 -I -B figure.py LOGDIR OUT.pdf
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from guard import guard; guard()
import numpy as np, matplotlib; matplotlib.use('pdf'); import matplotlib.pyplot as plt
plt.rcParams.update({'font.size': 8, 'font.family': 'serif', 'mathtext.fontset': 'cm', 'axes.linewidth': .6, 'pdf.fonttype': 42})
import loop1; L = loop1.magnet(); h = L['h']; y = np.concatenate([np.linspace(-60, -3, 200), np.linspace(-3, 6, 240)[1:], np.linspace(6, 36, 90)[1:]]); y = np.where(abs(y) < 1e-6, 1e-4, y); X = np.stack([0*y, y, 0*y+h]); B = loop1.loop_field(X, X, L)[0]; b = [(q.l[0]+q.h[0])/2 for q in B]; m = np.sqrt(sum(q*q for q in b))
fig, ax = plt.subplots(1, 3, figsize=(6.9, 2.5), gridspec_kw=dict(width_ratios=[1, 1.05, 1.05]))
ax[0].semilogy(y, m, 'k', lw=1); ax[0].set_xlabel('$y$ (mm) on the beam axis'); ax[0].set_ylabel('$|B|$ (tesla)'); ax[0].axvspan(0, 36, color='.93', lw=0); a2 = ax[0].twinx(); a2.plot(y, np.degrees(np.unwrap(np.arctan2(b[1], b[2]))), color='#b04000', lw=.9, ls='--'); a2.set_ylabel('direction of $B$ (degrees)', color='#b04000'); a2.set_yticks([0, -90, -180] if a2.get_ylim()[0] < -90 else [0, 90, 180]); ax[0].set_title('(a) field on the axis', fontsize=8)
def rows(n):
    r = []
    for l in open(os.path.join(sys.argv[1], 'loop1_%s.log' % n)):
        q = re.match(r'\S+\s+([\d.]+)\.\.([\d.]+)\s+share \S+\s+loss <= (\S+).*ball +(\d+) um, paths up (\S+?)\.\.(\S+) down (\S+?)\.\.(\S+) mm', l)
        if q: r.append([float(v) for v in q.groups()])
    return r
for a, n, t in ((ax[1], 'H', '(b) hydrogen, 30 mm'), (ax[2], '107Ag', '(c) $^{107}$Ag, 35 mm')):
    for v1, v2, lo, rho, u0, u1, d0, d1 in rows(n):
        for p, q, c in ((u0, u1, '#1f4e9c'), (d0, d1, '#b04000')): a.fill_between([v1, v2], p-rho/1e3, q+rho/1e3, color=c, alpha=.25, lw=0); a.fill_between([v1, v2], p, q, color=c, alpha=.8, lw=0)
    a.axhspan(-.015, .015, color='.45', lw=0); a.set_xlabel('speed (m/s)'); a.set_title(t, fontsize=8); a.set_ylim(-.62, .62)
ax[1].set_ylabel('$z-h$ (mm)'); ax[2].set_yticklabels([]); ax[2].set_xticks([400, 600, 800]); fig.tight_layout(w_pad=1.4); fig.savefig(sys.argv[2], metadata={'CreationDate': None}); print('figure written')
