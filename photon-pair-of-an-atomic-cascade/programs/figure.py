"""Draws figure.pdf: the best CHSH value in the limit alpha -> 0 against the opening angle (formulas of the paper); the dots are the direct sums stored by a2_spin.py.   usage: figure.py LOGDIR"""
import os, re, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard()
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
D = sys.argv[1]; s = open(os.path.join(D, 'a2.log')).read(); x, y = map(float, re.search(r'x=([\d.]+) y=([\d.]+)', s).groups()); bx, by = x*x/(1+x*x), y*y/(1+y*y)
def S(G, c): m = np.cos(c); N = 4/3*G[0]+G[2]*(m*m*(1+m)**2)/6; V = 2*G[2]*((m*m+4*m+7)/12)**2/N; W = 2*G[1]*((1+m)/2)**2/N; return 2*np.sqrt(V*V+np.maximum(V*V, W*W))
c = np.linspace(0, np.pi/2, 400); fig, ax = plt.subplots(figsize=(5.6, 3.7))
for G, H, name, lab, col in (((1, 1, 1), None, 'nospin', r'levels $0$-$1$-$0$ (hydrogen without spin)', 'k'),
      ((2/3, 5/9, 1/3), (2/3, 5/9*(1-bx/8), 1/3*(1-3*bx/8)), 'j=3/2', r'hydrogen $3s$-$2p$-$1s$ with spin, line $2p_{3/2}$', 'C0'),
      ((1, 7/9, 1/3), (1, 5/9*(1-bx/8)+2/9*(1-by/2), 1/3*(1-3*bx/8)), 'both', r'the same, both lines, all delays', 'C3')):
    ax.plot(np.degrees(c), S(G, c), color=col, lw=1.6, label=lab)
    if H: ax.plot(np.degrees(c), S(H, c), color=col, lw=1.1, ls='--')
    p = [tuple(map(float, q)) for q in re.findall(r'case %s angle=([\d.]+) V=\S+ W=\S+ Smax=([\d.]+)' % re.escape(name), s)]; ax.plot([q[0] for q in p], [q[1] for q in p], 'o', color=col, ms=4)
ax.plot([], [], color='.4', lw=1.1, ls='--', label='with proton spin'); ax.text(52, 1.86, r'$2p_{3/2}$', fontsize=9, color='C0'); ax.text(24, 1.62, 'both lines', fontsize=9, color='C3'); ax.axhline(2, color='.5', lw=.8); ax.text(1, 1.87, r'$S\leq2$: no violation', fontsize=8, color='.35')
ax.set_xlim(0, 90); ax.set_ylim(1, 2.95); ax.set_xlabel(r'half opening angle $\chi$ of the two cones (degrees)'); ax.set_ylabel(r'largest CHSH value $S_{\max}$'); ax.legend(fontsize=7.5, loc='lower left')
ax.set_title(r'Main terms of Theorems 1 and 2 (limit $\alpha\to0$): formulas, not a measurement', fontsize=8.5)
fig.tight_layout(); fig.savefig(os.path.join(D, 'figure.pdf'), metadata={'CreationDate': None}); check(250); print('RESULT figure done')
