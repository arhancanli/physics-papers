# Figure 1: coupling-temperature plane, square lattice, kappa = 4t = 10 W.  Needs numpy and matplotlib.
import math, sys, numpy as np, matplotlib; matplotlib.use('pdf'); import matplotlib.pyplot as plt
plt.rcParams.update({'font.size': 9, 'font.family': 'serif', 'mathtext.fontset': 'cm'})
R = 10.                                                       # kappa/W
rows = [(17, 4), (20, 2), (25, 1), (32, 2/3), (40, .5), (52, .4), (80, 1/3), (120, .25), (210, .2), (400, 1/6), (1000, 2/15)]   # certified
def root(f, a=1e-3, b=1e7):
    for _ in range(200):
        m = math.sqrt(a*b); a, b = (m, b) if f(m) < 0 else (a, m)
    return b
k = np.sort(np.concatenate([np.geomspace(.3, 3000, 500)]+[[a*(1-1e-9), a] for a, _ in rows]))
C = [root(lambda T: T**3-4*x*R*(39+2*math.log(1/math.tanh(math.log(1+T/(4*R))/4)))) for x in k]      # Theorem 2, T in units of W
A = [root(lambda T: T**3-2**25*x*R*(1+math.log(1+R/4/T))) for x in k]                                 # record 24372238
B = 6000/16*R/k                                                                                       # record 24414616
ours = np.array([min(c, min([y for a, y in rows if a <= x], default=1e9)) for x, c in zip(k, C)]); th = np.minimum(A, B)
f, ax = plt.subplots(figsize=(6.1, 3.9)); top = 2e4
ax.fill_between(k, th, top, color='#9fb8d8', lw=0); ax.fill_between(k, ours, th, color='#bfe0b4', lw=0); ax.fill_between(k, .03, ours, color='#f4f1ea', lw=0)
ax.plot(k, th, color='#27507f', lw=1.3); ax.plot(k, ours, color='#2a6b1d', lw=1.6)
ax.axhline(.1, color='k', ls=':', lw=1); ax.axvline(25, ymax=.27, color='#2a6b1d', ls='--', lw=.7)
ax.set_xscale('log'); ax.set_yscale('log'); ax.set_xlim(.3, 3000); ax.set_ylim(.03, top)
ax.set_xlabel(r'coupling $U/\kappa$   ($\kappa=2dt$ = hopping sum per site)'); ax.set_ylabel(r'temperature $T/\Omega$')
ax.text(3, 3500, 'no pair order: records [1, 2]', color='#1c3a5e', ha='center'); ax.text(3, 75, 'no pair order: Theorem 2\n(exponent 2/3 as in [1])', color='#1d4b14', ha='center', va='center')
ax.text(330, 1.35, 'no pair order:\nTheorem 1', color='#1d4b14', ha='center', va='center')
ax.text(1.6, .9, 'OPEN\n(no theorem)', ha='center', va='center', color='#7a4a12', fontsize=11); ax.text(.34, .113, r'highest $T_c$ in simulations, about $\Omega/10$ [5]', fontsize=7.5, va='bottom')
ax.annotate(r'$U=25\kappa,\ T=\Omega$', (25, 1), (33, 1.25), fontsize=8, color='#1d4b14')
f.tight_layout(pad=.4); f.savefig(sys.argv[1] if len(sys.argv) > 1 else '../figure1.pdf', metadata={'CreationDate': None})
i = [int(np.argmin(abs(k-x))) for x in (1, 25.2, 80.5, 1000)]; print("k, ours, Theorem 2, records:", [(round(k[j], 1), round(float(ours[j]), 3), round(C[j], 1), round(float(th[j]), 1)) for j in i])
