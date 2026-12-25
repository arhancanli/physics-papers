# draws figure-loss.pdf (loss against speed at one frequency, full crystal) and figure-waves.pdf (which waves the charge can excite).  usage: figure.py data > FILE  (one minute), then figure.py FILE FOLDER
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.check(95)
import numpy as np
from math import pi, sqrt
n, r0, w = 1.5, .4, .1; b = np.array([.3, .1]); ainv = 4*pi/3+4*pi/(n*n-1)
def D(v, nphi=6):                      # residues of the unreduced response; the wave number w/v is reduced to the zone, the field of the charge is not
    kz = w/v; c = kz-2*pi*round(kz/2/pi); tot = 0
    for ph in (np.arange(nphi)+.37)*2*pi/nphi:
        d = np.array([np.cos(ph), np.sin(ph)]); N = lambda s: ainv*np.eye(3)-cr.M(np.array([*(sqrt(s)*d), c]), w)
        for j in (0, 1):               # the two upper zeros lie outside the sphere |K| = w; there the eigenvalues of N increase with s
            lo, hi = max(w*w-c*c, 0)+1e-9*w*w, 4*n*n*w*w-c*c; ok = hi > lo and np.linalg.eigvalsh(N(lo))[j] < 0
            if ok:
                for _ in range(36):
                    s = (lo+hi)/2; lo, hi = (lo, s) if np.linalg.eigvalsh(N(s))[j] > 0 else (s, hi)
                h = min(1e-3*w*w, s/2); u = np.linalg.eigh(N(s))[1][:, j]; g = u@((N(s+h)-N(s-h))/(2*h))@u
            if ok: tot += abs(np.vdot(u, cr.f(sqrt(s)*d, w, v, b, 20)))**2/g
    return tot*2*pi/nphi/(8*pi*pi)
if sys.argv[1] == 'data':
    from crystal import Crystal; cr = Crystal(r0, 9)
    lo = lambda m: w/(2*pi*m+n*w*1.02); hi = lambda m: w/(2*pi*m-n*w*1.02)
    vs = np.concatenate([np.linspace(lo(2), hi(2), 21), [.0088, .011, .014], np.linspace(lo(1), hi(1), 25), [.019, .03, .06, .15, .3, .5, .6, .65, .66, .664, .666, .6662, .6664, .6666, .6668, .667, .668, .67, .672, .675, .68, .685, .69], np.linspace(.7, .99, 14)])
    d = np.array([D(v) for v in vs])
    print('v D FT'); [print(f'{v:.5f} {x:.6f} {max(0, 1-1/(n*v)**2):.6f}') for v, x in zip(vs, d)]
else:
    import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
    vs, d = np.loadtxt(sys.argv[1], skiprows=1, usecols=(0, 1)).T; out = sys.argv[2]; v1 = np.linspace(n**-1, 1, 300)
    fig, ax = plt.subplots(1, 2, figsize=(9.2, 3.5), gridspec_kw=dict(width_ratios=[1.25, 1]))
    ax[0].semilogx(vs, d, 'k.-', ms=4, lw=.8, label='crystal of atoms, path $(0.3,0.1)$'); ax[0].semilogx(v1, 1-1/(n*v1)**2, color='tab:blue', lw=3, alpha=.45, label='Frank-Tamm, $1-c^2/(nv)^2$')
    ax[0].axvspan(w/(2*pi-n*w), 1/n, color='0.9'); ax[0].text(.1, .3, 'exactly dark\nat this frequency', ha='center', fontsize=9); ax[0].set_xlabel('speed $v/c$'); ax[0].set_ylabel('loss $D$ at the frequency $\\omega$'); ax[0].legend(fontsize=8, loc='upper right'); ax[0].set_xlim(.0068, 1.05); ax[0].set_ylim(-.04, None); ax[0].set_title('along a crystal axis, $\\omega a/c=0.1$, $n=1.5$', fontsize=9)
    m = (vs > .65) & (vs < .691); ax[1].plot(vs[m], d[m], 'k.-', ms=5, lw=.8); ax[1].plot(np.r_[.6, v1], np.r_[0, 1-1/(n*v1)**2], color='tab:blue', lw=3, alpha=.45); ax[1].set_xlim(.655, .69); ax[1].set_ylim(-.004, .075); ax[1].set_xlabel('speed $v/c$'); ax[1].set_title('the same, near the threshold', fontsize=9)
    fig.tight_layout(); fig.savefig(out+'/figure-loss.pdf'); plt.close(fig)
    fig, ax = plt.subplots(figsize=(8.6, 3.0)); th = np.linspace(0, 2*pi, 200); k = 1.0
    for m in (0, 1): ax.plot(6.2*m+k*np.cos(th), k*np.sin(th), color='tab:blue', lw=2)
    c = .741; ax.axvline(c, color='k', lw=1.2); ax.axvline(1.75, color='0.45', lw=1.2, ls='--'); ax.axvline(5.5, color='tab:red', lw=1.2, ls=':')
    s = sqrt(1-c*c); ax.annotate('', (c, s), (0, 0), arrowprops=dict(arrowstyle='->', lw=1.4)); ax.plot([c, c], [s, -s], 'ko', ms=5); ax.plot([5.5]*2, [sqrt(1-.49), -sqrt(1-.49)], 'o', color='tab:red', ms=5)
    a = np.linspace(0, np.arccos(c), 30); ax.plot(.35*np.cos(a), .35*np.sin(a), 'k', lw=.8); ax.text(.4, .1, '$\\theta$', fontsize=11); ax.text(-1.2, -1.36, 'light waves $|K|=n\\omega/c$', color='tab:blue', fontsize=9); ax.text(7.5, -1.36, 'the same waves, one period $2\\pi/a$ further', ha='right', color='tab:blue', fontsize=9)
    ax.text(c-.1, 1.25, 'fast: $v>c/n$', fontsize=9, ha='right'); ax.text(1.83, 1.25, 'slower: no wave, dark', fontsize=9, color='0.35'); ax.text(5.42, 1.25, 'very slow: umklapp', fontsize=9, color='tab:red', ha='right')
    ax.plot(0, 0, 'k.', ms=3); ax.set_xlim(-1.3, 7.6); ax.set_ylim(-1.5, 1.5); ax.set_aspect('equal'); ax.set_xlabel('wave number along the path (vertical lines: $K_z=\\omega/v$)'); ax.set_ylabel('across'); ax.set_yticks([]); ax.set_xticks([0, 6.2]); ax.set_xticklabels(['$0$', '$2\\pi/a$']); fig.tight_layout(); fig.savefig(out+'/figure-waves.pdf')
    print('figures drawn, MB', round(guard.mem()))
