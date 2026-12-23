"""Draws the cubic trial state (field nearest to kappa = 1, t = 1.93) in the plane z = 0; no part of any proof.  usage: figure_cubic.py OUT.pdf"""
import sys, os, json; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, matplotlib; matplotlib.use('pdf'); import matplotlib.pyplot as plt
F = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fields.json'))); T = min(F[1:], key=lambda T: abs(T['design'][0] - 1) + abs(T['design'][1] - 1.93)); print('design', T['design'])
def Q(x, y, z):
    q = np.zeros(x.shape + (3, 3))
    for k, a, b in T['modes']: p = 2 * np.pi * (k[0] * x + k[1] * y + k[2] * z); q += (np.cos(p)[..., None, None] * np.array(a) - np.sin(p)[..., None, None] * np.array(b)) / T['den']
    return q
fig, axs = plt.subplots(1, 2, figsize=(7.2, 3.35), constrained_layout=True); v = np.linspace(0, 2, 241); w = (np.arange(40) + .5) / 20
top = max(np.linalg.eigvalsh(Q(*np.meshgrid(v, v, indexing='ij'), z))[..., 2].max() for z in (0, .25))
for ax, z, name in zip(axs, (0., .25), ('$z=0$', '$z=1/4$ of the period')):
    x, y = np.meshgrid(v, v, indexing='ij'); e = np.linalg.eigvalsh(Q(x, y, z))[..., 2]; im = ax.pcolormesh(x, y, e, cmap='YlGnBu', vmin=0, vmax=top, shading='gouraud', rasterized=True)
    x, y = np.meshgrid(w, w, indexing='ij'); l, u = np.linalg.eigh(Q(x, y, z)); d = u[..., 2] * .021; ax.plot(np.stack([x - d[..., 0], x + d[..., 0]]).reshape(2, -1), np.stack([y - d[..., 1], y + d[..., 1]]).reshape(2, -1), color='k', lw=.6)
    ax.set_aspect('equal'); ax.set_title(name, fontsize=9); ax.set_xticks([0, 1, 2]); ax.set_yticks([0, 1, 2]); ax.tick_params(labelsize=8); ax.set_xlim(0, 2); ax.set_ylim(0, 2)
cb = fig.colorbar(im, ax=axs, shrink=.85); cb.set_label('largest eigenvalue of $Q$', fontsize=8); cb.ax.tick_params(labelsize=7); fig.savefig(sys.argv[1], dpi=200, metadata={'Creator': None, 'Producer': None, 'CreationDate': None}); print('RESULT figure_cubic done')
