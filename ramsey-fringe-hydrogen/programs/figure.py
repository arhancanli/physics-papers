# draws figure.pdf from the stored logs.  usage: python3 -I -B figure.py [LOGDIR]
import os, re, sys; here = os.path.dirname(os.path.abspath(__file__))
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
L = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, 'logs'); c = open(os.path.join(L, 'controls.log')).read(); b = open(os.path.join(L, 'bound_arb.log')).read()
matplotlib.rcParams.update({'font.size': 9, 'font.family': 'serif', 'mathtext.fontset': 'cm', 'pdf.fonttype': 42})
fig, (p, q) = plt.subplots(1, 2, figsize=(7.4, 3.15), gridspec_kw=dict(width_ratios=(1, 1.02)))
D = 250.; e = np.linspace(-2.2, 2.2, 801); v = np.linspace(900, 1100, 201)[:, None]; f = (np.sin(np.pi/2*1000/v)**2*np.cos(e*D*2*np.pi/2/v)**2).mean(0); w = .0116+.0613*abs(e)
p.fill_between(e*D, f-w, f+w, color='0.82', lw=0, label='band of Theorem B(a)'); p.plot(e*D, f, 'k', lw=1.1, label='mean of the formula'); p.axvline(D, color='0.5', lw=.6, ls=':'); p.axvline(-D, color='0.5', lw=.6, ls=':')
p.set_xlabel(r'$(\omega-\omega_0-Z)/2\pi$ in Hz'); p.set_ylabel('transition probability'); p.set_ylim(-.16, 1.32); p.set_xlim(-550, 550); p.legend(frameon=False, loc='upper center', fontsize=8, ncol=1, borderaxespad=.2)
V = [float(x) for l in c.split('C. ')[1].splitlines() if l.startswith('   v =') for x in re.findall(r'([-+]\d\.\d+e-\d+)', l)[:4]]; S = [float(x) for x in re.findall(r'([-+]\d\.\d+e-\d+)$', c.split('B. ')[1].split('C. ')[0], re.M)]; B = float(re.search(r'^A eps.* = ([\d.e+-]+) w0', b, re.M)[1])
R = [('quadratic Zeeman shift $Z$', 7.81e-12, None, 'tab:blue'), ('simulated distance from $\\omega_0+Z$', min(V), max(V), 'tab:blue'), ('bound of Theorem B(c)', B, None, 'k'), ('time dilation, 900 to 1100 m/s', 4.5e-12, 6.7e-12, 'tab:red'), ('running phase $10^{-4}kz$', S[1], None, 'tab:red'), ('zone phase $10^{-5}$ rad', S[0], None, 'tab:red'), ('drive amplitude $1\\pm10^{-5}$', abs(S[4]), abs(S[3]), 'tab:red')]
for i, (n, a, z, col) in enumerate(R):
    y = len(R)-1-i
    if z: q.plot([a, z], [y, y], color=col, lw=5, solid_capstyle='butt')
    else: q.plot([a], [y], 'o', color=col, ms=5.5)
q.axvline(B, color='k', lw=.6, ls=':'); q.set_xscale('log'); q.set_xlim(1.5e-14, 2e-11); q.set_ylim(-.6, len(R)-.4); q.set_yticks(range(len(R))[::-1]); q.set_yticklabels([r[0] for r in R], fontsize=8); q.set_xlabel(r'modulus of the shift, in units of $\omega_0$')
for a in (p, q): a.spines[['top', 'right']].set_visible(False)
fig.tight_layout(w_pad=1.2); fig.savefig(os.path.join(here, '..', 'figure.pdf'), metadata=dict(CreationDate=None, Creator=None, Producer=None)); print('RESULT done')
