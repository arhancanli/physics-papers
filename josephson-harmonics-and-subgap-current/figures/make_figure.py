#!/usr/bin/env python3
"""make_figure.py OUT1.json OUT2.json FIGURE.pdf : the figure of the paper from the outputs of the two programs"""
import sys, json, numpy as np
import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
a, b = json.load(open(sys.argv[1])), json.load(open(sys.argv[2])); plt.rcParams.update({'font.size': 9, 'font.family': 'serif'}); KP = 2/(15*np.pi); k4 = 5-15*np.pi/16
f, (u, v) = plt.subplots(1, 2, figsize=(6.9, 2.9))
x = np.logspace(-3.3, np.log10(2), 300); hi = 100*KP*x/(.25+k4*KP*x); lo = 100*.0277*x/(.25+4*.0277*x); u.fill_between(100*x, lo, hi, color='C0', alpha=.3, lw=0, label='every distribution (proved)')
r, q = 100*np.array(a['rho']), 100*np.array(a['r']); u.plot(r, q, '.', color='C0', ms=1.5, alpha=.6, rasterized=True, label='random sets of channels'); u.plot(100*x, 100*x/8, 'k--', lw=1, label='leading order, $\\rho/8$')
u.set_xscale('log'); u.set_yscale('log'); u.set_xlim(.1, 200); u.set_ylim(.01, 25); u.axhline(2.4, color='C3', lw=.8); u.text(.12, 2.75, '2.4 per cent', color='C3', fontsize=7.5); u.set_xlabel('sub-gap conductance $G_A/G_N$, per cent'); u.set_ylabel('$|E_2|/E_1$, per cent'); u.legend(frameon=False, fontsize=7, loc='lower right'); u.set_title('(a) one electrode normal', fontsize=9)
p, lam, rows = b['pair_1_0.85_1.2']; p, lam = np.array(p), np.array(lam); g = np.linspace(p.min(), p.max(), 400)[1:-1]; L, U = [], []
for z in g:
    y = [lam[i]+(lam[j]-lam[i])*(z-p[i])/(p[j]-p[i]) for i in range(p.size) for j in range(p.size) if p[i] <= z <= p[j] and p[j] > p[i]]; L.append(min(y)); U.append(max(y))
v.fill_between(g, L, U, color='C0', alpha=.3, lw=0, label='every distribution (computed)'); v.plot(p, lam, 'o-', color='C0', ms=2.5, lw=1, label='all channels equal'); v.axvline(.85/1.2, color='.5', ls=':', lw=1); v.text(.85/1.2-.055, .0172, 'resistor', rotation=90, color='.4', fontsize=7.5, ha='left', va='bottom')
v.set_xlabel('$I(0.85\\,\\Delta/e)\\,/\\,I(1.2\\,\\Delta/e)$'); v.set_ylabel('$2e|E_2|\\,/\\,[h\\,I(1.2\\,\\Delta/e)]$'); v.set_ylim(.0115, .0262); v.legend(frameon=False, fontsize=7, loc='upper left'); v.set_title('(b) both electrodes superconducting', fontsize=9)
f.tight_layout(); f.savefig(sys.argv[3], dpi=250)
