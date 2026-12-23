"""Draws the four kinds of states: regions v > level in a cube of side 26 (about four wavelengths), by ray casting; no part of any proof.  usage: figure_states.py OUT.png"""
import os, sys, json; from fractions import Fraction; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, matplotlib; matplotlib.use('agg'); import matplotlib.pyplot as plt
from scipy.ndimage import map_coordinates
from phases import make, best
X = {}; [X.update(json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), n)))) for n in ('crystals.json', 'gyroids.json')]; SIDE, M, PX = 26., 64, 460
def table(name):               # crystal of the paper on a grid over one cubic cell of side 2 pi/sqrt(g)
    T = X[name]; U = np.zeros((M,) * 3, complex); g = np.sqrt(float(Fraction(T['g']))); a = 2 * np.pi / g
    for h, v in T['coef']: U[tuple(x % M for x in h)] = v / T['den']
    u = np.fft.ifftn(U).real * M ** 3; return lambda p: map_coordinates(u, [(p[..., i] / a * M) for i in range(3)], order=1, mode='grid-wrap')
def layers(p): e, g, A = L; return sum(a * np.sqrt(2) * np.cos(np.sqrt(g * q) * p[..., 2]) for a, q in zip(A, Pl.q))
def cylinders(p):              # hexagonal star along the direction x
    e, g, A = H; s = 0
    for a, q, lab, n in zip(A, Ph.q, Ph.lab, range(4)):
        ks = [(h, k) for h in range(-4, 5) for k in range(-4, 5) if h * h + k * k + h * k == round(q)]; s = s + a / np.sqrt(len(ks)) * sum(np.cos(np.sqrt(g) * ((h + k / 2) * p[..., 1] + np.sqrt(.75) * k * p[..., 2])) for h, k in ks)
    return s
Pl, Ph = make('L'), make('H'); L, H = best(Pl, 'L', 4, -2.2), best(Ph, 'H', 4, -2.2); FIELDS = ((layers, 'layers', '#8fb3d9'), (cylinders, 'hexagonal cylinders', '#8fc7a3'), (table('cubic-7'), 'body-centred cubic crystal', '#e0a46c'), (table('double-gyroid-11'), 'double gyroid', '#c98bb0'))
d = np.array([-1., -.62, -.48]); d /= np.linalg.norm(d); r = np.cross(d, [0, 0, 1.]); r /= np.linalg.norm(r); up = np.cross(r, d); light = np.array([.45, .15, .88]); light /= np.linalg.norm(light)
s = np.linspace(-.86, .86, PX) * SIDE; sx, sy = np.meshgrid(s, s[::-1]); o = sx[..., None] * r + sy[..., None] * up + SIDE / 2 - 2 * SIDE * d
t0 = np.max(np.minimum(-o / d, (SIDE - o) / d), -1); t1 = np.min(np.maximum(-o / d, (SIDE - o) / d), -1); hit = t1 > t0 + 1e-6; face = np.argmax(np.minimum(-o / d, (SIDE - o) / d), -1)
fig, axs = plt.subplots(1, 4, figsize=(9.6, 2.65)); o, t0, t1, face = o[hit], t0[hit], t1[hit], face[hit]
for ax, (f, name, col) in zip(axs, FIELDS):
    z = np.random.default_rng(0).uniform(0, 4 * SIDE, (200000, 3)); lev = np.quantile(f(z), .5 if name == 'layers' else .72); n = 420; img = np.ones((PX, PX, 3)); sh = np.zeros(len(o)); found = np.zeros(len(o), bool); tt = np.zeros(len(o)); prev = f(o + t0[:, None] * d) - lev; cap = prev > 0; found |= cap; tt[cap] = t0[cap]; last = t0.copy()
    for i in range(1, n + 1):
        w = ~found
        if not w.any(): break
        t = t0[w] + (t1[w] - t0[w]) * i / n; v = f(o[w] + t[:, None] * d) - lev; c = v > 0; j = np.flatnonzero(w)[c]; tt[j] = last[j] + (t[c] - last[j]) * (-prev[j]) / (v[c] - prev[j]); found[j] = True; last[w] = t; prev[w] = v
    p = o + tt[:, None] * d; N = np.stack([f(p - .15 * np.eye(3)[i]) - f(p + .15 * np.eye(3)[i]) for i in range(3)], -1); N /= np.linalg.norm(N, axis=-1)[:, None] + 1e-12; N[cap] = np.eye(3)[face[cap]]; sh = .38 + .62 * np.clip(N @ light, 0, 1); sh[cap] = np.array([.80, .66, 1.])[face[cap]] * 1.0
    base = np.array(matplotlib.colors.to_rgb(col)); C = np.ones((len(o), 3)) * .965; depth = 1 - .25 * (tt - t0) / (SIDE * 1.8); C[found] = np.clip(base * (sh * depth)[:, None] * 1.12, 0, 1)[found]; C[cap] = np.clip((.35 * np.ones(3) + .65 * base) * sh[:, None], 0, 1)[cap]; img[hit] = C; ax.imshow(img, interpolation='lanczos'); ax.set_title(name, fontsize=10); ax.axis('off')
fig.subplots_adjust(left=.005, right=.995, top=.9, bottom=.005, wspace=.02); fig.savefig(sys.argv[1], dpi=230, metadata={'Software': None}); print('RESULT figure_states done OK')
