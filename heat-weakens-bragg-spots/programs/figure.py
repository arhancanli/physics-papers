"""Draws figure.pdf from the logs of a1_monte_carlo.py: height, width and foot of a spot against temperature.   usage: figure.py LOGDIR"""
import os, re, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard(250)
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
D = sys.argv[1]; Ts = (0.1, 0.25, 0.5, 1, 2, 4)
def rd(L, T):
    s = open(os.path.join(D, 'a1_L%d_T%g.log' % (L, T))).read(); v = {k: (float(x), float(e)) for k, x, e in re.findall(r'(\w+)=([-\d.e]+)\+-([\d.e+-]+)', s)}; v['cos'] = float(re.search(r'cosbound=([-\d.e]+)', s)[1]); return v
fig, ax = plt.subplots(1, 3, figsize=(11, 3.6))
for L, c, m in ((8, 'C0', 'o'), (12, 'C3', 's')):
    r = [rd(L, T) for T in Ts]
    for i, k in enumerate(('height', 'width', 'foot')): ax[i].errorbar(Ts, [v[k][0] for v in r], [v[k][1] for v in r], fmt=c+m+'-', ms=4, lw=1, capsize=2, label='Monte Carlo, $L=%d$' % L)
    print('L=%d ' % L+' '.join('T=%g:%.3f/%.4f/%.2f' % (T, v['height'][0], v['width'][0], v['foot'][0]) for T, v in zip(Ts, r)))
    if L == 12: ax[0].plot(Ts, [v['cos'] for v in r], 'k:', label=r'proved lower bound $\cos^2(|Q|\sigma)$')
    if L == 12: ax[2].plot(Ts, [2.25*v['csq'][0]*T/v['K'][0] for T, v in zip(Ts, r)], 'k:', label=r'proved lower bound for $e(\kappa)\,S(\kappa)$')
ax[0].set_ylim(0, 1); ax[0].set_title('height: heat weakens the spot'); ax[0].set_ylabel(r'$I(G)/N^2$'); ax[1].axhline(1, color='k', ls=':', label='motionless block'); ax[1].set_ylim(0.9, 1.1); ax[1].set_title('width: heat does not broaden it')
ax[1].set_ylabel('full width / width of the motionless block'); ax[2].set_title('diffuse foot'); ax[2].set_ylabel(r'$e(\kappa)\,S(\kappa)$ at the smallest $\kappa$'); ax[2].set_ylim(0, None)
for x in ax: x.set_xscale('log'); x.set_xticks(Ts); x.set_xticklabels(['%g' % T for T in Ts]); x.minorticks_off(); x.set_xlabel('temperature $T$'); x.legend(fontsize=7, loc='best')
fig.tight_layout(); fig.savefig(os.path.join(D, 'figure.pdf'), metadata={'CreationDate': None}); check(250); print('RESULT figure done')
