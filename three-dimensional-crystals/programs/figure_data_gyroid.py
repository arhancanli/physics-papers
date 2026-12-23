"""Floating point except for the gyroids of the paper, no part of any proof: data of Figure 2 (right), Figure 3 (right) and Table 4.  usage: figure_data_gyroid.py"""
import os, sys, json; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
import numpy as np
from phases import make, best, Phase, G230
from mixtures_gyroid import envelope
from program_d import energy
here = os.path.dirname(os.path.abspath(__file__)); load = lambda n: json.load(open(os.path.join(here, n + '.json'))); P = {n: make(n, 2) for n in 'LH'}; Gy = Phase(G230, 3, np.eye(3), 72, 40)      # |h|^2 <= 72: with |h|^2 <= 48 the energy of the gyroid is too high by up to 0.012
def gyr(k, t): return min(float(Gy.solve(np.r_[2.8 * s, 2.8 * r, np.zeros(len(Gy.q) - 2)], k, t, .158, it=40)[2]) for s, r in ((1, .36), (-1, -.36), (1, -.36), (-1, .36)))
e = lambda n, k, t: gyr(k, t) if n == 'G' else float(best(P[n], n, k, t)[0]); xy = lambda L: ' '.join('(%.4g,%.5g)' % p for p in L)
def mix(k, t): z = envelope(k, t); return min(z[0], z[4]), z[2], z[3]
E = {n: tuple(map(float, energy(T))) for n, T in load('gyroids').items()}; own = lambda k, t: min(k * a + t * b - c + d for a, b, c, d in E.values()); c = {(C['kappa'], C['t']): float(F(C['c'])) for C in load('certificates-2')['certificates']}
for ks, ts in (('3', '-47/20'), ('3', '-41/20'), ('3', '-7/4'), ('4', '-51/20'), ('4', '-11/5'), ('4', '-37/20'), ('5', '-13/5'), ('5', '-23/10'), ('5', '-2')):
    k, t = float(F(ks)), float(F(ts)); m = mix(k, t); print('kappa %s t %s: layers %.4f hexagonal %.4f mixture %.4f means %.2f %.2f certified %.4f gyroid %.4f best %.4f' % (ks, ts, e('L', k, t), e('H', k, t), m[0], m[1], m[2], c[ks, ts], own(k, t), e('G', k, t)), flush=True)
T = np.linspace(-2.55, -1.85, 15); M = {t: mix(4., t)[0] for t in T}; col = sorted((float(F(t)), v) for (k, t), v in c.items() if k == '4')
print('kappa 4, bound minus mixture x1000:', xy([(t, 1000 * (np.interp(t, *zip(*col)) - M[t])) for t in T])); print('kappa 4, gyroids minus mixture x1000:', xy([(t, 1000 * (own(4., t) - M[t])) for t in T])); print('kappa 4, best gyroid minus mixture x1000:', xy([(t, 1000 * (e('G', 4., t) - M[t])) for t in T]), flush=True)
up, lo = [], []
for k in (2, 2.5, 3, 3.5, 4, 4.5, 5, 6, 7, 7.5):   # the best gyroid and the best mixture have equal energy
    f = lambda t: e('G', k, t) - mix(k, t)[0]; t0 = min(np.arange(-2.7, -1.75, .1), key=f)
    if f(t0) >= 0: print('kappa %g: no such t' % k); continue
    for L, w in ((up, .8), (lo, -1.)):
        a, b = t0, t0 + w
        for _ in range(9): m = (a + b) / 2; a, b = (m, b) if f(m) < 0 else (a, m)
        L.append((k, (a + b) / 2))
print('gyroid = mixture, upper:', xy(up)); print('gyroid = mixture, lower:', xy(lo)); print('RESULT figure_data_gyroid done OK')
