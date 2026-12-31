#!/usr/bin/env python3
"""Figure 1. usage: python3 figure.py OUT.pdf LOG      needs numpy and matplotlib; LOG = logs/omnigenity.log (source of the numbers in panel c)"""
import sys, re, math
import numpy as np, matplotlib
matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib import cm
plt.rcParams.update({'font.size': 8, 'font.family': 'serif', 'mathtext.fontset': 'cm', 'axes.linewidth': .6})
fig = plt.figure(figsize=(6.9, 2.35)); M, N, iota, a = 1, 3, .618, .2
B = lambda t, z: 1+a*np.cos(M*t-N*z)
xyz = lambda t, z, r=1.: ((3+r*np.cos(t))*np.cos(z), (3+r*np.cos(t))*np.sin(z), r*np.sin(t))
ax = fig.add_axes([-.03, -.06, .355, 1.08], projection='3d'); t, z = np.meshgrid(np.linspace(0, 2*np.pi, 60), np.linspace(0, 2*np.pi, 150))
ax.plot_surface(*xyz(t, z), facecolors=cm.viridis((B(t, z)-1+a)/(2*a)), rstride=1, cstride=1, linewidth=0, antialiased=False, shade=False, rasterized=True)
el, az = math.radians(48), math.radians(-60); eye = np.array([math.cos(el)*math.cos(az), math.cos(el)*math.sin(az), math.sin(el)])
p = np.linspace(-2.6, .9, 1500); th = 1.2+iota*p; P = np.array(xyz(th, p, 1.02)); nrm = np.array([np.cos(th)*np.cos(p), np.cos(th)*np.sin(p), np.sin(th)]); vis = eye@nrm > .05
for m, c, w in ((vis, 'white', 1.0), (vis & (B(th, p) < 1.08), 'red', 1.8)):
    Q = P.copy(); Q[:, ~m] = np.nan; ax.plot(*Q, color=c, lw=w, zorder=10)
ax.view_init(48, -60); ax.set_box_aspect((8, 8, 2.1), zoom=1.22); ax.set_axis_off(); ax.text2D(.13, .93, '(a)', transform=ax.transAxes)
ax = fig.add_axes([.375, .19, .255, .73]); x = np.linspace(-.4, 13.2, 800); f = 1+a*np.cos(x); b = 1.08; xb = math.acos((b-1)/a)
ax.plot(x, f, color='k', lw=1); ax.axhline(1+a, color='.6', lw=.6, ls=':'); ax.text(13.1, 1.206, r'$M$', ha='right', va='bottom')
for k in (0, 1):
    l, r = 2*np.pi*k+xb, 2*np.pi*(k+1)-xb; s = np.linspace(l, r, 100); ax.fill_between(s, 1+a*np.cos(s), b, color='red', alpha=.18, lw=0); ax.plot([l, r], [b, b], color='red', lw=1.4)
    ax.text((l+r)/2, b+.008, r'$w(b)$', ha='center', va='bottom', color='red')
ax.set(xlabel=r'$X$ along the field line', ylabel=r'$|B|$', xlim=(-.4, 13.2), ylim=(.78, 1.25), xticks=[], yticks=[.8, 1., 1.2]); ax.text(.02, .92, '(b)', transform=ax.transAxes)
ax = fig.add_axes([.725, .19, .265, .73]); L = open(sys.argv[2]).read()
for (mu, row), mk in zip(re.findall(r'D mu = ([\d.]+), smallest error for N = 1\.\.\d: ([\d.e\- ]+)', L), 'os^'):
    v = [float(q) for q in row.split()]; ax.semilogy(range(1, len(v)+1), v, mk+'-', ms=3.5, lw=.8, label=r'$\mu=%s$' % mu)
ax.set(xlabel=r'harmonics $N$', ylabel='smallest error (linear model)', xticks=range(1, 7)); ax.legend(frameon=False, fontsize=7); ax.text(.03, .05, '(c)', transform=ax.transAxes)
fig.savefig(sys.argv[1], dpi=260)
