"""draws ../figure.pdf from logs/boxes.json"""
import json, os, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
here = os.path.dirname(os.path.abspath(__file__)); B = json.load(open(here+'/logs/boxes.json')); plt.rcParams.update({'font.size': 9, 'font.family': 'serif', 'pdf.fonttype': 42})
fig, (p, q) = plt.subplots(1, 2, figsize=(7.2, 3.3), gridspec_kw=dict(width_ratios=[1.25, 1])); lo = 3e-4; dark, light = '#2b5c8a', '#a9c7e0'; seen = set()
for (a1, a2, u1, u2), n1, n0 in B:
    if u2 == 0:
        top = n0 or n1; p.add_patch(Rectangle((a1, lo), a2-a1, top-lo, fc=dark if n0 else light, ec='white', lw=.4, label=None if (n0 > 0) in seen else ('order proved for all smaller $\\nu$' if n0 else 'heavy atoms only'))); seen.add(n0 > 0)
p.plot([.95, .95], [.065, .103], color='#b03020', lw=4, solid_capstyle='butt'); p.annotate('polyacetylene\n(set without repulsion)', (.95, .082), (.60, .165), ha='center', fontsize=8, arrowprops=dict(arrowstyle='-', lw=.6))
p.set_yscale('log'); p.set_xlim(0, 1.12); p.set_ylim(lo, .4); p.set_xlabel('$a=t/J$'); p.set_ylabel('$\\nu=\\hbar\\omega/J$'); p.set_title('no repulsion ($u=0$)', fontsize=9); p.legend(loc='lower left', fontsize=7.5, framealpha=.95)
for (a1, a2, u1, u2), n1, n0 in B:
    if u2 > 0 and not n0: q.add_patch(Rectangle((a1, u1), a2-a1, u2-u1, fc=light, ec='none'))
for (a1, a2, u1, u2), n1, n0 in B:
    if n0 and u2 > 0: q.add_patch(Rectangle((a1, u1), a2-a1, u2-u1, fc=dark, ec=dark, lw=1.2))
end = max(k[1] for k, n1, n0 in B if k[3] == 0 and n0); q.plot([0, end], [0, 0], color=dark, lw=4, solid_capstyle='butt', clip_on=False)
q.plot([.95], [0], marker='*', ms=11, color='#b03020', clip_on=False, zorder=5); q.annotate('fit without\nrepulsion', (.95, .05), (1.45, 1.0), fontsize=8, arrowprops=dict(arrowstyle='-', lw=.6)); q.plot([2.6], [8], marker='D', ms=6, color='#b03020'); q.annotate('fit with repulsion', (2.6, 8), (1.25, 8.35), fontsize=8)
rep = [k for k, n1, n0 in B if n0 and k[3] > 0]
if rep: k = max(rep, key=lambda k: k[2]); q.annotate('box%s of Table 1\n(with repulsion)' % ('es' if len(rep) > 1 else ''), (k[1]+.03, (k[2]+k[3])/2), (1.35, 4.7), fontsize=8, arrowprops=dict(arrowstyle='-', lw=.6))
q.set_xlim(0, 3); q.set_ylim(0, 9); q.set_xlabel('$a=t/J$'); q.set_ylabel('$u=U/J$'); q.set_title('with repulsion', fontsize=9); fig.tight_layout(); fig.savefig(here+'/../figure.pdf'); print('RESULT figure written')
