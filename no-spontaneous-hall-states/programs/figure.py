# Figure 1: (a) gluing of two copies, (b) honeycomb lattice with the mirror lines, (c) plane of the couplings U and V
import numpy as np, sys, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt; from matplotlib.patches import Arc, FancyBboxPatch, Polygon
plt.rcParams.update({'font.size': 9, 'pdf.fonttype': 42, 'mathtext.fontset': 'cm'}); fig, ax = plt.subplots(1, 3, figsize=(10.2, 3.35), gridspec_kw=dict(width_ratios=[1.12, 1.1, .95])); blue, red, grey = '#2a5caa', '#b8402a', '#777777'
def loop(a, x, y, ccw, col, r=.27):
    a.add_patch(Arc((x, y), 2 * r, 2 * r, theta1=40, theta2=365, color=col, lw=1.8)); th = np.deg2rad(365 if ccw else 40); s = 1 if ccw else -1
    a.annotate('', xy=(x + r * np.cos(th + s * .25), y + r * np.sin(th + s * .25)), xytext=(x + r * np.cos(th - s * .1), y + r * np.sin(th - s * .1)), arrowprops=dict(arrowstyle='-|>', color=col, lw=1.8, mutation_scale=11))
a = ax[0]; a.set_xlim(-.2, 6.25); a.set_ylim(-1.05, 3.3)
def pair(x, up, dn, title):
    for y, ccw, lab, col in ((2., up, r'$\uparrow$', blue), (.55, dn, r'$\downarrow$', red)):
        a.add_patch(FancyBboxPatch((x, y - .42), 1.5, .84, boxstyle='round,pad=.03', fc='#f3f5fa' if col == blue else '#fbf2ef', ec=grey, lw=.8)); loop(a, x + .95, y, ccw, col); a.text(x + .28, y, lab, ha='center', va='center', fontsize=13, color=col)
    for k in range(5): a.plot([x + .2 + .28 * k] * 2, [.99, 1.56], color=grey, lw=.8, ls=':')
    a.text(x + .75, 2.62, title, ha='center', va='bottom', fontsize=8.6)
pair(0, True, True, 'Hall state'); pair(2.35, True, False, 'mirror pair'); pair(4.45, False, True, 'mirror pair'); a.text(1.93, 1.27, r'$\leq$', fontsize=15, ha='center', va='center'); a.text(4.16, 1.27, r'$\times$', fontsize=13, ha='center', va='center')
a.text(.75, -.18, r'$Z(p,q)^2$', ha='center'); a.text(3.1, -.18, r'$Z(p,p)$', ha='center'); a.text(5.2, -.18, r'$Z(q,q)$', ha='center'); a.text(3.0, -.75, 'the coupling (dotted) prefers mirror pairs', ha='center', fontsize=8.6); a.set_title('(a) two copies', fontsize=10); a.axis('off'); a.set_aspect('equal')
a = ax[1]; s3 = np.sqrt(3); v1, v2 = np.array([1.5, s3 / 2]), np.array([1.5, -s3 / 2]); xl, yl = (-2.6, 5.1), (-2.75, 2.95); A = [i * v1 + j * v2 for i in range(-5, 6) for j in range(-5, 6)]
cen = np.array([-1., 0]); tri = [cen + k for k in (np.zeros(2), v1, v2)]; a.add_patch(Polygon(tri, closed=True, fc='#ffe9a8', ec='none', zorder=0))
for p in A:
    for e in (np.array([1., 0]), np.array([-.5, s3 / 2]), np.array([-.5, -s3 / 2])): a.plot(*zip(p, p + e), color='#444444', lw=1.1, zorder=2)
    a.plot(*p, 'o', ms=4.2, color='k', zorder=3); a.plot(*(p + [1., 0]), 'o', ms=4.2, mfc='w', mec='k', zorder=3)
for ang in (90, 30, -30):
    n = np.array([-np.sin(np.deg2rad(ang)), np.cos(np.deg2rad(ang))]); u = np.array([np.cos(np.deg2rad(ang)), np.sin(np.deg2rad(ang))])
    for k in range(-6, 7): p = cen + 1.5 * k * n; a.plot(*zip(p - 12 * u, p + 12 * u), color=blue, lw=.7, ls='--', alpha=.65, zorder=1)
a.plot([.5, .5], yl, color=blue, lw=2, zorder=1); a.text(.72, -2.35, r'$P$', color=blue, fontsize=11, zorder=5, bbox=dict(fc='w', ec='none', pad=.4)); a.text(-.08, -.42, r'$x$', fontsize=10, ha='center', zorder=5, bbox=dict(fc='w', ec='none', pad=.3, alpha=.8)); a.text(1.12, -.42, r"$x'$", fontsize=10, ha='center', zorder=5, bbox=dict(fc='w', ec='none', pad=.3, alpha=.8))
a.annotate('', xy=(.86, 0), xytext=(.14, 0), arrowprops=dict(arrowstyle='-|>', color=red, lw=2, mutation_scale=12), zorder=6); a.set_xlim(*xl); a.set_ylim(*yl); a.set_aspect('equal'); a.axis('off'); a.set_title('(b) mirror lines of the honeycomb lattice', fontsize=10)
a = ax[2]; V = np.linspace(0, 1.5, 50); lo, hi = -4.5, 4.5; a.fill_between(V, 3 * V, hi, color='#cfe0f7', lw=0); a.fill_between(V, lo, -3 * V, color='#cfe0f7', lw=0); a.fill_between(V, -3 * V, 3 * V, color='#f1f1f1', lw=0); a.plot(V, 3 * V, color=blue, lw=1.4); a.plot(V, -3 * V, color=blue, lw=1.4)
a.set_xlim(0, 1.5); a.set_ylim(lo, hi); a.set_xlabel(r'$V$ (neighbours)'); a.set_ylabel(r'$U$ (same site)'); a.text(.04, 3.5, 'no Haldane mass,\nno Hall part', fontsize=8.2, va='center'); a.text(.04, -3.5, 'no Haldane mass,\nno Hall part', fontsize=8.2, va='center'); a.text(.62, 0, 'Haldane mass:\nnot decided here', fontsize=8.2, ha='left', va='center')
a.text(1.03, 3.75, r'$U=3V$', fontsize=9, color=blue, ha='right', va='center'); a.text(1.03, -3.75, r'$U=-3V$', fontsize=9, color=blue, ha='right', va='center'); a.set_yticks([-4, -2, 0, 2, 4]); a.set_xticks([0, .5, 1, 1.5])
a.set_title('(c) couplings on the honeycomb lattice', fontsize=10); fig.tight_layout(w_pad=.8); fig.savefig(sys.argv[1] if len(sys.argv) > 1 else 'figure1.pdf', metadata={'CreationDate': None, 'Producer': None, 'Creator': None})
if len(sys.argv) > 2: fig.savefig(sys.argv[2], dpi=170)
print('RESULT ok')
