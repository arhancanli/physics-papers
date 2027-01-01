# figure: map of the weight for the same uneven film, contacts on the rim and contacts inside. Needs matplotlib. python3 figure.py OUT.pdf
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from film import *
n = 96; M = Mesh(n); rng = np.random.default_rng(11); x = (np.arange(n) + .5) / n; X, Y = np.meshgrid(x, x, indexing='ij'); g = 0
for _ in range(14): a, b = rng.uniform(0, 1, 2); g = g + rng.normal(0, 1.3) * np.exp(-((X - a)**2 + (Y - b)**2) / .03)
s = np.exp(g - g.mean()); print('conductance ratio %.0f' % (s.max() / s.min()))
fig, ax = plt.subplots(1, 3, figsize=(10.2, 3.5), gridspec_kw=dict(wspace=.28)); ext = (0, 1, 0, 1)
im = ax[0].imshow(np.log10(s).T, origin='lower', extent=ext, cmap='viridis'); ax[0].set_title('log10 of the sheet conductance', fontsize=9); plt.colorbar(im, ax=ax[0], fraction=.046, pad=.03)
m = n // 2; lab = [((0, m), (m, 0), (n, m), (m, n)), ((18, 18), (78, 18), (78, 78), (18, 78))]
lab[0] = ((0, 30), (60, 0), (n, 50), (40, n))
for k, t in ((0, 'weight, contacts on the rim'), (1, 'weight, contacts inside')):
    L = []
    for i, j in lab[k]: e = np.zeros(len(M.P)); e[M.id[i, j]] = 1; L.append(e)
    w = potential(M, [s.ravel()[:, None, None] * ONE], L)[1][0]; c = np.bincount(M.cell, w, n * n).reshape(n, n) * n * n
    print(t, 'W+ %.4f W- %.4f' % (w[w > 0].sum(), -w[w < 0].sum())); im = ax[k + 1].imshow(c.T, origin='lower', extent=ext, cmap='RdBu', vmin=-5, vmax=5); ax[k + 1].set_title(t, fontsize=9); cb = plt.colorbar(im, ax=ax[k + 1], fraction=.046, pad=.03, extend='both')
    for q, (i, j) in enumerate(lab[k]):
        ax[k + 1].plot(i / n, j / n, 'ko', ms=5, clip_on=False); dx, dy = (.5 - i / n, .5 - j / n); d = np.hypot(dx, dy); ax[k + 1].text(i / n + .09 * dx / d, j / n + .09 * dy / d, str(q + 1), ha='center', va='center', fontsize=10, weight='bold')
for a in ax: a.set_xticks([]); a.set_yticks([])
fig.savefig(sys.argv[1], bbox_inches='tight'); fig.savefig(sys.argv[1].replace('.pdf', '_preview.png'), bbox_inches='tight', dpi=110) if len(sys.argv) > 2 else None
