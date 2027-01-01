#!/usr/bin/env python3
"""make_figure.py OUT1.json FIGURE.pdf : the figure of the paper from the output of harmonic_check.py"""
import sys, json, math, numpy as np
import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
d = json.load(open(sys.argv[1])); plt.rcParams.update({'font.size': 9, 'font.family': 'serif'}); P0 = 32/(9*math.pi); C0 = d['C0']
f, (a, b) = plt.subplots(1, 2, figsize=(6.9, 2.75))
q = np.logspace(-2, 2, 400); a.plot(q, [100*(P0-1) if t < 1 else 100/(1/(P0-1)+t*t/C0) for t in q], 'k--', lw=1, label='proved ceiling, $|s|\\leq 1$')
t = np.array(d['class_max']); a.plot(t[:,0], 100*(t[:,1]-1), 'o-', color='C3', ms=4, lw=1, label='largest found, $|s|\\leq 1$')
h = np.array(d['hard_spheres']); h = h[h[:,0] >= .01]; a.plot(h[:,0], 100*(h[:,1]-1), 's-', color='C0', ms=3, lw=1, label='hard spheres')
a.set_xscale('log'); a.set_xlabel('mass ratio $m/M$'); a.set_ylabel('$\\tau_E$ above the floor, per cent'); a.legend(frameon=False, fontsize=7.5); a.set_ylim(-.3, 22); a.set_title('(a)', loc='left', fontsize=9)
p = np.array(d['power']); b.plot(p[:,0], 100*(p[:,3]-1), 'k--', lw=1, label='proved ceiling'); b.plot(p[:,0], 100*(p[:,1]-1), 's-', color='C0', ms=3, lw=1, label='computed')
b.axhline(0, color='.6', lw=.8); b.set_xlabel('exponent $s$ of the rate $\\nu\\propto g^{\\,s}$, $m=M$'); b.legend(frameon=False, fontsize=7.5); b.set_title('(b)', loc='left', fontsize=9)
f.tight_layout(); f.savefig(sys.argv[2])
