"""Draws figure.pdf: illustration of the formulas; the points of the right panel are read from the output of a1_formulas.py.   usage: figure.py LOGDIR"""
import os, re, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard()
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
D = sys.argv[1]; s = open(os.path.join(D, 'a1.log')).read()
fig, ax = plt.subplots(1, 3, figsize=(9, 3.3))
y = np.linspace(-9, 9, 1501); L = lambda z: 1/(2*np.pi)/(z**2+.25)                # Gamma = 1; u = (e_x+e_z)/sqrt2: weights 1/4, 1/2, 1/4
for i, b in enumerate((0, .5, 2, 6)):
    f = .25*L(y-b)+.5*L(y)+.25*L(y+b); ax[0].plot(y, f+.45*i, 'C%d' % i, lw=1.3); ax[0].text(-14.6, .45*i+.04, r'$B=%g\,\Gamma$' % b if b else '$B=0$', fontsize=9, color='C%d' % i)
ax[0].set_xlabel(r'$(\omega-\omega_0^{\prime})/\Gamma$'); ax[0].set_yticks([]); ax[0].set_xlim(-15, 9); ax[0].set_xticks([-5, 0, 5]); ax[0].set_title('normal triplet: from one line to three', fontsize=10)
for row, n in ((1, 'D1'), (0, 'D2')):
    for t in re.search(r'pattern %s: (.*)' % n, s)[1].split():
        x, k, w = t.split(','); a, _, c = x.partition('/'); x = int(a)/int(c or 1)
        ax[1].plot([x, x], [row, row+2.2*float(w)], 'C0-' if k == 'pi' else 'C3--', lw=1.8)
    if row: [ax[1].text(v, row-.11, t, fontsize=9, ha='center') for v, t in ((-4/3, '-4/3'), (-2/3, '-2/3'), (2/3, '2/3'), (4/3, '4/3'))]
    ax[1].axhline(row, color='k', lw=.6); ax[1].text(-2.25, row+.55, '$D_%s$' % n[1], fontsize=10)
ax[1].set_xlim(-2.4, 2.4); ax[1].set_ylim(-.05, 1.95); ax[1].set_yticks([]); ax[1].set_xticks([-5/3, -1, -1/3, 1/3, 1, 5/3]); ax[1].set_xticklabels(['-5/3', '-1', '-1/3', '1/3', '1', '5/3'])
ax[1].set_xlabel(r'(frequency $-$ frequency at $B=0$)$/B$'); ax[1].set_title(r"Land$\'e$ pattern in a weak field".replace(r"$\'e$", u'\u00e9'), fontsize=10)
x = np.linspace(0, 5.3, 300); h = [[float(q) for q in m] for m in re.findall(r'hanle J=3/2 x=([\d.]+) contrast=([\d.]+) turn_deg=(-?[\d.]+)', s)]
ax[2].plot(x, .6/np.sqrt(1+x*x), 'C0', lw=1.3); ax[2].plot([q[0] for q in h], [q[1] for q in h], 'C0o', ms=4); ax[2].set_ylabel('contrast', color='C0'); ax[2].set_ylim(0, .7); ax[2].set_xlabel(r'$x=2g_J\mu_{\rm B}B/(\hbar\Gamma)$')
z = ax[2].twinx(); z.plot(x, np.degrees(np.arctan(x))/2, 'C3--', lw=1.3); z.plot([q[0] for q in h], [q[2] for q in h], 'C3s', ms=4); z.set_ylabel('turn of the plane (degrees)', color='C3'); z.set_ylim(0, 45); ax[2].set_title(r'Hanle effect, $2p_{3/2}\to1s$', fontsize=10)
fig.tight_layout(); fig.savefig(os.path.join(D, 'figure.pdf'), metadata={'CreationDate': None}); print('points', len(h)); check(250); print('RESULT figure done')
