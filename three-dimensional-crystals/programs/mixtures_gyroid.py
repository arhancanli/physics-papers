"""Floating point, no part of any proof: the best mixture of layers and hexagonal cylinders at total mean value zero, compared with the certified constant (exact) and the double gyroid of Theorem B (exact),
at the 25 corners and the 16 cell centres of the window.  Two methods: duality, max over mu of the minimum of e + mu m over pattern, cell and local mean m; and the chord between the two actual states found.  usage: mixtures_gyroid.py"""
import sys, os, json; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from fractions import Fraction as F
from states import State, coords
from program_d import energy
here = os.path.dirname(os.path.abspath(__file__)); load = lambda n: json.load(open(os.path.join(here, n + '.json'))); q3 = np.sqrt(3) / 2; pat = {'hex': (np.array([[q3, 0], [.5, 1.]]), (32, 32), (7, 7)), 'lay': (np.eye(2), (48, 2), (11, 0))}
def sol(p, k, t, mu, m, free=True):
    B, N, hm = pat[p]; s = State(k, t, B, N, 9., hm, mu if free else None, m); X = coords(N, B); v = m + (2.5 * np.cos(X[0]) if p == 'lay' else 1.1 * (np.cos(X[1]) + 2 * np.cos(X[1] / 2) * np.cos(q3 * X[0]))); e, x = s.solve(s.start(v), 1500, 1e-8); return e, s.fields(x)[1]
def envelope(k, t):                   # dual value, mu, the two means, chord
    lo, hi, best = 0., 5., None
    for _ in range(26):
        mu = (lo + hi) / 2; eh, mh = sol('hex', k, t, mu, -.2); el, ml = sol('lay', k, t, mu, .4)
        if best is None or min(eh, el) > best[0]: best = (min(eh, el), mu, mh, ml)
        lo, hi = (mu, hi) if el < eh else (lo, mu)
        if abs(el - eh) < 1e-7: break
    _, mu, mh, ml = best; e1, e2 = sol('hex', k, t, 0, mh, False)[0], sol('lay', k, t, 0, ml, False)[0]; return *best, (e1 * ml - e2 * mh) / (ml - mh)
if __name__ == '__main__':
    X = {n: energy(T) for n, T in load('gyroids').items()}; c = {(F(C['kappa']), F(C['t'])): F(C['c']) for C in load('certificates-2')['certificates']}; pts = {}
    for z in load('cells-2'):
        E = X[z['crystal']]; P = [(F(k), F(t)) for k, t in z['corners']]; e = lambda k, t: k * E[0] + t * E[1] - E[2] + E[3]; m = tuple(sum(p[i] for p in P) / 4 for i in (0, 1)); pts[m] = (sum(c[p] for p in P) / 4, e(*m))
        for p in P: pts[p] = (c[p], min(e(*p), pts.get(p, (0, 0))[1]))
    bad = 0; g1 = []; g2 = []; dif = 0
    for (k, t), (b, g) in sorted(pts.items()):
        d, mu, mh, ml, ch = envelope(float(k), float(t)); x = min(d, ch); dif = max(dif, abs(d - ch)); bad += x <= g or x <= b; g1.append((x - float(g)) / abs(float(g))); g2.append(x - float(b))
        print('kappa %.3f t %.4f %s: mixture %.5f (chord %.5f), means %.3f %.3f, mu %.3f, certified %.5f, gyroid %.5f, mixture - gyroid %.5f, mixture - certified %.5f' % (k, t, 'corner' if (k, t) in c else 'centre', d, ch, mh, ml, mu, b, g, x - float(g), x - float(b)), flush=True)
    print('relative distance mixture - gyroid from %.2f to %.2f percent; mixture - certified from %.4f to %.4f, at the corners at most %.4f; the two methods differ by at most %.1e' % (100 * min(g1), 100 * max(g1), min(g2), max(g2), max(x for x, p in zip(g2, sorted(pts)) if p in c), dif))
    print('RESULT mixtures_gyroid, %d points, mixtures above the bound and above the gyroid at all of them' % len(pts), 'OK' if not bad else 'FAIL')
