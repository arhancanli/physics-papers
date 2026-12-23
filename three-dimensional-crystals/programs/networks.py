"""Floating point, no part of any proof: is each crystal of Theorem B a double gyroid? Connected components of the set where T is largest (30 percent of the volume) on a periodic grid, and of its complement.  usage: networks.py"""
import json, os
import numpy as np
from scipy.ndimage import label
def components(M):
    L, n = label(M); p = list(range(n + 1)); c = {}
    def f(a):
        while p[a] != a: a = p[a]
        return a
    for ax in range(3):
        a, b = np.take(L, 0, ax).ravel(), np.take(L, -1, ax).ravel(); w = (a > 0) & (b > 0)
        for x, y in set(zip(a[w].tolist(), b[w].tolist())): p[f(x)] = f(y)
    for i, k in zip(*np.unique(L[L > 0], return_counts=True)): c[f(i)] = c.get(f(i), 0) + int(k)
    return sorted(c.values(), reverse=True)
N = 48; ok = True
for n, T in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'gyroids.json'))).items():
    U = np.zeros((N,) * 3)
    for h, v in T['coef']: U[tuple(x % N for x in h)] += v / T['den']
    v = np.fft.ifftn(U).real * N ** 3; q = np.quantile(v, .7); a, b = components(v > q), components(v < q); g = len(a) == 2 and abs(a[0] - a[1]) < .01 * a[0] and len(b) == 1; ok &= g; print(n, 'components with large T: %s grid points; the rest has %d component' % (a, len(b)), 'OK' if g else 'FAIL', flush=True)
print('RESULT networks, two equal networks in all crystals', 'OK' if ok else 'FAIL')
