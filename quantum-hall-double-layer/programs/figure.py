"""Data and picture: overlap with 111, lowest levels, sign map of the mixed second difference (torus D = 8)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bilayer import *
here = os.path.dirname(os.path.abspath(__file__)); D = 8; Q = quads(D, D); V11 = V2_torus(D, coul(0)); ds = np.array([.05, .25, .5, .75, 1, 1.25, 1.5, 1.75, 2, 2.5, 3, 3.5, 4])
def torus(D, ds):
    Q = quads(D, D); V11 = V2_torus(D, coul(0)); S = [basis(D, D//2, D//2, K) for K in range(D)]; P = [pattern(s, Q) for s in S]; K0 = D*(D-1)//2 % D; ov, lev = [], []
    for d in ds:
        a = amp(Q, D, V11, V2_torus(D, coul(d))); w = []
        for K in range(D):
            e, v = low(ham(S[K], P[K], a), 3); w.append(e)
            if K == K0: ov.append(abs(s111(S[K], D) @ v[:, 0]))
        lev.append(w)
    return np.array(ov), np.array(lev), K0
def sphere(D, ds):
    Q = quads(D, D, sphere=True); s = basis(D, D//2, D//2, Lz=D*(D-1)//2); p = pattern(s, Q); V11, _ = V2_sphere(D, 0.0)
    return np.array([abs(s111(s, D) @ low(ham(s, p, amp(Q, D, V11, V2_sphere(D, d)[0])), 1)[1][:, 0]) for d in ds])
o6, _, _ = torus(6, ds); o8, lev, K0 = torus(8, ds); s8 = sphere(8, ds)
maps = {}
for d in (1.0, 2.0):
    a = amp(Q, D, V11, V2_torus(D, coul(d))); E = np.zeros((D+1, D+1))
    for i in range(D+1):
        for j in range(i, D+1):
            m = []
            for K in range(D):
                s = basis(D, i, j, K)
                if len(s) and i+j > 1: m.append(low(ham(s, pattern(s, Q), a), 1)[0][0])
            E[i, j] = E[j, i] = min(m) if m else 0.0
    maps[d] = E[1:, 1:]+E[:-1, :-1]-E[1:, :-1]-E[:-1, 1:]
guard()
with open(os.path.join(here, 'logs', 'figure_data.txt'), 'w') as f:
    f.write('d, overlap torus 6, torus 8, sphere 8, first level above the ground state (torus 8)\n'+'\n'.join(f'{d:.2f} {a:.5f} {b:.5f} {c:.5f} {np.sort(l.ravel())[1]-l.min():.6f}' for d, a, b, c, l in zip(ds, o6, o8, s8, lev))+'\n')
    for d, m in maps.items(): f.write(f'mixed second difference D=8 torus d={d}; row N1 -> N1+1 (0..7), column N2 -> N2+1\n'+'\n'.join(' '.join(f'{x:+.4f}' for x in r) for r in m)+'\n')
import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
plt.rcParams.update({'font.size': 8, 'axes.spines.top': False, 'axes.spines.right': False}); fig, ax = plt.subplots(1, 3, figsize=(7.2, 2.45), constrained_layout=True)
ax[0].plot(ds, o8, 'o-', ms=3, color='#1f4e79', label='torus, 4+4'); ax[0].plot(ds, s8, 's-', ms=3, color='#c55a11', label='sphere, 4+4'); ax[0].plot(ds, o6, '^-', ms=3, color='#7f7f7f', label='torus, 3+3')
ax[0].axhline(70**-.5, color='k', lw=.8, ls=':'); ax[0].text(0.05, 70**-.5-.055, 'proved bound, 4+4', fontsize=6.5); ax[0].set(xlabel='layer distance $d/\\ell$', ylabel='overlap with 111', ylim=(0, 1.03)); ax[0].legend(frameon=False, fontsize=7)
g = lev.min(axis=(1, 2))
for K in range(D):
    for n in range(3): ax[1].plot(ds, lev[:, K, n]-g, '-', lw=.9, color='#c55a11' if K == K0 else '#9db7d5', zorder=3 if K == K0 else 1)
ax[1].set(xlabel='layer distance $d/\\ell$', ylabel='energy above ground state ($e^2/\\epsilon\\ell$)', ylim=(-.004, .2)); ax[1].text(1.2, .185, 'orange: momentum of 111', fontsize=6.5, color='#c55a11')
m = maps[2.0]; v = np.abs(m).max(); im = ax[2].imshow(np.arcsinh(m/.003).T, origin='lower', cmap='RdBu_r', vmin=-np.arcsinh(v/.003), vmax=np.arcsinh(v/.003), extent=(0, 8, 0, 8)); ax[2].plot([0, 8], [8, 0], 'k-', lw=.8)
ax[2].set(xlabel='electrons in layer 1', ylabel='electrons in layer 2'); ax[2].spines[['top', 'right']].set_visible(True); ax[2].set_title('mixed second difference, $d=2\\ell$', fontsize=7.5)
for i in range(8):
    for j in range(8): ax[2].text(i+.5, j+.5, '+' if m[i, j] > 1e-9 else ('-' if m[i, j] < -1e-9 else '0'), ha='center', va='center', fontsize=7)
fig.savefig(os.path.join(here, '..', 'figures', 'levels.pdf')); fig.savefig(sys.argv[1], dpi=170) if len(sys.argv) > 1 else None; print(f'peak {peak():.0f} MB')
