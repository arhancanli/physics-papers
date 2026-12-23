"""Floating-point data; no part of the proof. usage: figure_data.py
1. energies (meV) along K - Gamma - M - K' for w_AB = 110 meV, ratio 0.8, 1.05 degrees, rotated Dirac matrices (Figure 1), one line of coordinates per band
2. for each line of Table 1: largest |E| of the pair and smallest |E| of the other bands over all k
3. Table 2: certified enclosures at Gamma as a function of the cut-off (Lemma 3.3)"""
import numpy as np
from scipy.optimize import minimize
from cert_a import Cut, enclose, units, GAMMA, S3, ROWS, squares, outside_kite
sc, al, ph = units(110.0, 5944.0, 1.05); K, M, K1 = np.zeros(2), np.array([0, -0.5]), np.array([0, -1.0]); path = []; s = 0.0
for a, b, n in ((K, GAMMA, 40), (GAMMA, M, 34), (M, K1, 20)):
    L = np.hypot(*(b - a)); path += [(s + L * i / n, a + (b - a) * i / n) for i in range(n)]; s += L
path.append((s, K1)); c = Cut(np.array([-0.4, -0.5]), 7.0); e = np.linalg.eigvalsh(c.ham(np.array([p for _, p in path]), al, 0.8, ph)) * sc; m = c.n
for j in range(m - 4, m + 4): print("band %+d:" % (j - m + (j >= m)), " ".join("(%.3f,%.2f)" % (x[0], v) for x, v in zip(path, e[:, j]) if abs(v) < 90))
c = Cut(np.array([-0.43, -0.13]), 6.0); m = c.n; p = squares(1 / 64); p = GAMMA + p[~outside_kite(p, 0.0)]
for name, (w, ka, hv, th, Am, Bm, _, _) in ROWS.items():
    sc, al, ph = units(w, hv, th); f = lambda k: np.linalg.eigvalsh(c.ham(np.array(k).reshape(-1, 2), al, ka, ph))[:, m - 2:m + 2]; e = f(p); a, b = abs(e[:, 1:3]).max(1), abs(e[:, [0, 3]]).min(1)
    best = [minimize(g, p[i], method="Nelder-Mead", options=dict(xatol=1e-6, fatol=1e-10)).fun for g, i in ((lambda k: -abs(f(k)[0, 1:3]).max(), a.argmax()), (lambda k: abs(f(k)[0, [0, 3]]).min(), b.argmin()))]
    print("row %s: largest |E| of the pair %.2f meV, smallest |E| of the others %.2f meV" % (name, -best[0] * sc, best[1] * sc))
sc, al, ph = units(110.0, 5944.0, 1.05)
for R in (4.0, 4.5, 5.0, 6.0, 7.0):
    c = Cut(GAMMA, R); lo, hi = (x[0] * sc for x in enclose(c, GAMMA[None], al, 0.8, ph, 0.6)); m = c.n; print("cut-off %.1f: %d sites, E_+ in [%.4f, %.4f], next in [%.4f, %.4f] meV" % (R, m, np.floor(lo[m] * 1e4) / 1e4, np.ceil(hi[m] * 1e4) / 1e4, np.floor(lo[m + 1] * 1e4) / 1e4, np.ceil(hi[m + 1] * 1e4) / 1e4))
