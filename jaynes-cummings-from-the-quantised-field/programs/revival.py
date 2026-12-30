"""Collapse and revival in the toy of toy.py (7 levels, 3 modes, p.A + A^2), coherent field with mean photon number m = 25; writes the curves of the figure."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss; guard()
import numpy as np
from math import pi, sqrt
from toy import atom, system, C
from formulas import weights, jc, formula
m = 25; nc = 50; E, K = atom(.15); v = 2*C[0]*abs(K[0, 1]); g = 5e-4; H, B, st = system(E, K, g, E[1], nc); ev, U = np.linalg.eigh(H); z = np.zeros(len(ev)); z[B + st*np.arange(nc)] = np.sqrt(weights(m, nc)); c = U.T@z
def toy(tau): return np.concatenate([np.sum(abs((U[B:2*B]*c)@np.exp(-1j*np.outer(ev, t/(g*v))))**2, axis=0) for t in np.array_split(tau, 20)])
val = lambda n, x: print('VALUE revival_%s %.8g' % (n, x)); tau = np.linspace(0, 2*pi*2.3*sqrt(m), 2401); P = toy(tau); J = jc(tau, m); F = formula(tau, m); K0 = formula(tau, m, 0., [0]); y = tau - 2*pi*sqrt(m); w = abs(y) < 3
val('toy_minus_jc', abs(P - J).max()); val('toy_minus_formula', abs(P - F).max()); val('toy_max', (P - .5)[abs(y) < pi*sqrt(m)].max()); val('formula_max', (F - .5)[abs(y) < pi*sqrt(m)].max()); val('toy_min', (P - .5)[abs(y) < pi*sqrt(m)].min()); val('continuous_max', (K0 - .5)[w].max()); val('continuous_minus_toy', abs(P - K0)[w].max())
for a in zip(tau, P, F, K0): print('CURVE %.5f %.5f %.5f %.5f' % a)
print('memory %.0f MB' % rss(200)); print('RESULT done')
