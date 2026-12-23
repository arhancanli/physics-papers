"""Floating point, no part of any proof: data of Figures 2 (left) and 3 (left), and the gyroid beside hexagonal cylinders at points of the window of Theorem C.  usage: figure_data.py"""
import os, sys, json; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
import numpy as np
from phases import make, best, Phase, G230, HEXM
from program_a import energy
here = os.path.dirname(os.path.abspath(__file__)); load = lambda n: json.load(open(os.path.join(here, n + '.json'))); cert, X, cells = load('certificates'), load('crystals'), load('cells')
P = {n: make(n, 2) for n in 'LHB'}; e = lambda n, k, t: float(best(P[n], n, k, t)[0]); E = {n: tuple(map(float, energy(T))) for n, T in X.items()}; val = lambda n, k, t: E[n][0] * k + E[n][1] * t - E[n][2] + E[n][3]
xy = lambda L: ' '.join('(%.4g,%.5g)' % p for p in L)
def root(f, a, b):             # f(a) < 0 < f(b)
    for _ in range(22): m = (a + b) / 2; a, b = (m, b) if f(m) < 0 else (a, m)
    return (a + b) / 2
print('single star: bcc negative below t = 16/135 = %.5f, hexagonal below 4/45 = %.5f' % (16 / 135, 4 / 45))
ks = (.6, .8, 1, 1.5, 2, 3, 4, 6, 10, 20, 40)
print('bcc = 0:', xy([(k, root(lambda t: 1. if e('B', k, t) > -1e-7 else -1., .05, .2)) for k in ks])); print('bcc = hexagonal:', xy([(k, root(lambda t: e('H', k, t) - e('B', k, t), -.3, .05)) for k in ks]))
ts = np.linspace(0, .13, 27); A = [z['crystal'] for z in cells if z['theorem'] == 'A' and not z['all_larger_kappa']]
print('kappa 4, hexagonal x1000:', xy([(t, 1000 * e('H', 4, t)) for t in ts])); print('kappa 4, best bcc x1000:', xy([(t, 1000 * e('B', 4, t)) for t in ts]))
print('kappa 4, bound x1000:', xy([(float(c['t']), 1000 * float(F(c['c']))) for c in cert['planar'] if c['kappa'] == '4']))
print('kappa 4, crystals x1000:', xy([(t, 1000 * min(val(n, 4, t) for n in A)) for t in np.linspace(.03, .12, 13)]))
G = Phase(G230, 3, np.eye(3), 72, 40)
def gy(k, t): return min(float(G.solve(np.r_[2.8 * s, 2.8 * r, np.zeros(len(G.q) - 2)], k, t, .158, it=40)[2]) for s, r in ((1, .36), (-1, -.36), (1, -.36), (-1, .36)))
for k, t in ((2, -1.6), (2, -2.8), (4, -1.6), (4, -1.8), (4, -2.84), (4, -3.3), (8, -2), (8, -2.2), (8, -3.2)): h, g = e('H', k, t), gy(k, t); print('kappa %g t %g: layers %.4f hexagonal %.4f gyroid (|h|^2<=72) %.4f, gyroid below hexagonal %s' % (k, t, e('L', k, t), h, g, g < h), flush=True)
print('RESULT figure_data done OK')
