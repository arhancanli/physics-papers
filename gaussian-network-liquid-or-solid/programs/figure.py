# Figure 1 and the rows of Table 1. Usage: figure.py shear_modulus.log figure1.pdf
import re, sys, numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
rows = {}
for line in open(sys.argv[1]):
    m = re.match(r'RESULT lambda=(\S+) strands=(\S+) p0=\S+ L=(\S+) w=\S+ h=(\S+) .*\| G=([\d.]+)\(([\d.]+)\)', line)
    if m: rows.setdefault((float(m[1]), float(m[2]), float(m[4])), []).append((float(m[3]), float(m[5]), float(m[6])))
p0 = .9; rr = np.linspace(0, 9, 90001); p = p0 * np.exp(-rr ** 2 / 2)     # J = p (r1^2-r2^2)^2/(1-p); angular mean of (r1^2-r2^2)^2 is r^4/2
J = 2 * np.pi * np.sum(rr ** 5 / 2 * p / (1 - p)) * (rr[1] - rr[0])
for (lam, deg, h), v in sorted(rows.items(), key=lambda t: (t[0][0], t[0][2])): print(f"lambda={lam} strands={deg} h={h}: " + "  ".join(f"L={L:g} G={g:.3f}({e:.3f})" for L, g, e in v) + f"  pair bound {lam ** 2 / 8 * J:.2f}")
rng = np.random.default_rng(7); L = 8.; lam = 1.; N = rng.poisson(lam * L * L); x = rng.random((N, 2)) * L; cl = (x.min(1) < 1) | (x.max(1) > L - 1)
d2 = ((x[:, None] - x[None]) ** 2).sum(-1); A = np.triu(rng.random((N, N)) < p0 * np.exp(-d2 / 2), 1); A = A | A.T
h = .3; F = np.array([np.exp(h), np.exp(-h)]); X = x * F
def lw(i, y): r = ((y - X) ** 2).sum(1); w = np.where(A[i], -r / 2, np.log1p(-p0 * np.exp(-r / 2))); w[i] = 0; return w.sum()
for _ in range(1500):
    for i in np.flatnonzero(~cl):
        y = X[i] + (rng.random(2) - .5) * 1.6
        if (y > F).all() and (y < F * (L - 1)).all():
            if np.log(rng.random()) < lw(i, y) - lw(i, X[i]): X[i] = y
fig, ax = plt.subplots(1, 3, figsize=(10.2, 3.1), gridspec_kw=dict(width_ratios=[7, 7 * F[0], 8.5], wspace=.12))
for a, Y, S, t in ((ax[0], x, np.ones(2), 'time zero'), (ax[1], X, F, 'after the shear $h=0.3$')):
    for i, j in zip(*np.nonzero(np.triu(A))): a.plot(*Y[[i, j]].T, color='#4a7fb5', lw=.7, zorder=1)
    a.scatter(*Y[cl].T, s=13, c='k', marker='s', zorder=2); a.scatter(*Y[~cl].T, s=17, c='#d9822b', edgecolors='k', linewidths=.5, zorder=3)
    a.add_patch(plt.Rectangle((0, 0), *(L * S), fill=False, lw=1.2)); a.set_aspect('equal'); a.set_xlim(-.2, L * S[0] + .2); a.set_ylim(-.2, L + .2); a.axis('off'); a.set_title(t, fontsize=10)
a = ax[2]
for (lam, deg, h), v in sorted(rows.items()):
    if h: continue
    v = np.array(v); a.errorbar(v[:, 0], v[:, 1], v[:, 2], marker={2.3: 'v', 8.1: 'o', 22.6: 's'}[deg], ms=4.5, capsize=2.5, lw=1.1, label=f'{deg} strands')
a.set_yscale('log'); a.set_ylim(.03, 120); a.set_xlim(4.5, 20.5); a.set_xlabel('$L/a$'); a.set_title('modulus $G_L\\,a^2/k_{\\rm B}T$', fontsize=10); a.legend(fontsize=8, loc='center right', bbox_to_anchor=(1, .42)); a.yaxis.tick_right()
b = a.get_position(); a.set_position([b.x0 + .035, b.y0 + .06, b.width - .035, b.height - .06])
fig.savefig(sys.argv[2], bbox_inches='tight', metadata={'CreationDate': None}); print('RESULT ok')
