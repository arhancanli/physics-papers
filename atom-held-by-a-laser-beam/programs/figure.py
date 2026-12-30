# Figure of the paper: (a) the light potential of Theorem 2 in the plane y = 0 with the region Omega; (b) time until the error term reaches 0.01 against the order of averaging.   usage: figure.py OUTDIR
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard
guard()
import numpy as np, matplotlib
matplotlib.use('Agg'); import matplotlib.pyplot as plt, bound
s, b, U0 = 17.435985, 2.952625, 598.807
def I(x, z):
    X, Z = x/b, z/b-1j; q = s*np.sqrt(X*X+Z*Z+0j); q = np.where(abs(q) < 1e-6, 1e-6, q); S, C = np.sin(q), np.cos(q); j0, j1 = S/q, (S/q-C)/q**2; j2 = ((3/q**2-1)*S/q-3*C/q**2)/q**2
    a, c = j0-j1+s*s*X*X*j2+1j*s*j1*Z, s*s*Z*X*j2-1j*s*j1*X; return abs(a)**2+abs(c)**2
x, z = np.linspace(-6, 6, 401), np.linspace(-14, 14, 401); Z, X = np.meshgrid(z, x); V = U0*I(X, Z)/I(np.array(1e-7), np.array(0.))
plt.rcParams.update({'font.size': 9}); f, (A, B) = plt.subplots(1, 2, figsize=(7.2, 2.9), gridspec_kw={'width_ratios': [1.35, 1]})
m = A.pcolormesh(Z, X, V, cmap='magma_r', shading='auto', rasterized=True, vmin=0, vmax=600); f.colorbar(m, ax=A, label='depth in $\\mu$K', pad=.02)
g = np.linspace(-4, 4, 400)
for sg in (1, -1): A.plot(b*g*.9, sg*b*np.sqrt((g*g+1)*.19), 'c-', lw=1.2)
for sg in (1, -1): e = np.linspace(.9, 1, 60); A.plot(sg*4*b*e, b*np.sqrt(17*(1-e*e)), 'c-', lw=1.2); A.plot(sg*4*b*e, -b*np.sqrt(17*(1-e*e)), 'c-', lw=1.2)
A.set_xlabel('$z$ in $\\mu$m (along the beam)'); A.set_ylabel('$x$ in $\\mu$m'); A.set_title('(a) light potential and region $\\Omega$', fontsize=9)
om = 45.5633525291/1064*(1+1/float(bound.RATIO)); n, t = [], []
for N, N1 in ((2, 1), (3, 1), (4, 2), (5, 2), (6, 3), (7, 4), (8, 5)): _, y = bound.best_beta(4.2013e-5, om, N, N1, 3.76e-7, 1.84e-13, 4.5494); n.append(N); t.append(.01/y*2.42020e-17)
B.semilogy(n, t, 'ko-', ms=4); B.axhline(1.48e-6, color='tab:blue', ls='--', lw=.9); B.text(5.2, 2.2e-6, 'one oscillation', color='tab:blue', fontsize=8); B.axhline(1, color='tab:red', ls='--', lw=.9); B.text(2, 1.6, 'one second', color='tab:red', fontsize=8)
B.set_xlabel('order of averaging'); B.set_ylabel('time in s'); B.set_title('(b) time until the error bound is 0.01', fontsize=9); B.set_ylim(1e-10, 1e3)
f.tight_layout(); f.savefig(os.path.join(sys.argv[1], 'figure.pdf'), dpi=200, metadata={'CreationDate': None}); print('times', ' '.join('%.3g' % v for v in t)); print('RESULT figure done')
