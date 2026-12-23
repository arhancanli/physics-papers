"""Floating point: data of Figure 1 (kappa = 1) and the planar state quoted in the paper.  Not certified, no part of any proof.
usage: figure_data.py       prints t, best one-dimensional energy, cubic energy (best field of fields.json, amplitude and period adjusted), planar hexagonal energy"""
import sys, os, json; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.optimize import minimize
from search_fields import B, C, CUB, S6, helix, field, energy, pol
M = 24; n = np.rint(np.fft.fftfreq(M, 1 / M)).astype(int); g = np.stack(np.meshgrid(n, n, indexing='ij'), -1); A = np.array([[1, 0, 0], [.5, 3 ** .5 / 2, 0]])
K = g @ A; K2 = (K ** 2).sum(-1)[..., None]; MASK = (abs(g).max(-1) <= 5)[..., None]; CK = 1j * np.einsum('xyk,kab->xyab', K, C); back = lambda h: np.fft.ifftn(h, axes=(0, 1)).real * M * M; hat = lambda q: np.fft.fftn(q, axes=(0, 1)) / M ** 2 * MASK
def planar(v, t, x):
    q = v[:-1].reshape(M, M, 5); r = v[-1]; h = hat(q); q = back(h); c = np.einsum('xyab,xyb->xya', CK, h); M2, G, H = (abs(h) ** 2).sum(), (K2 * abs(h) ** 2).sum(), (h.conj() * c).sum().real
    n2 = (q ** 2).sum(-1); g3 = np.einsum('abc,...b,...c->...a', CUB, q, q); E = (t * M2 + x * (r * r * G + 2 * r * H)) / 4 - S6 * (g3 * q).sum(-1).mean() + (n2 ** 2).mean()
    d = back(hat(back(.5 * (t * h + x * (r * r * K2 * h + 2 * r * c))) - 3 * S6 * g3 + 4 * n2[..., None] * q)); return E * M * M, np.append(d.ravel(), M * M * x * (2 * r * G + 2 * H) / 4)
def main():
    F = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fields.json'))); mm = [energy(field({tuple(k): (np.array(a) + 1j * np.array(b)) / T['den'] for k, a, b in T['modes']}), 0., 0., 1.)[3] for T in F]
    def cubic(t, x):
        best = 0.
        for M2, G, H, M3, M4 in mm:
            a2, a3 = (t * M2 - x * H * H / G) / 4, S6 * M3; D = 9 * a3 * a3 - 32 * a2 * M4
            if D > 0: s = (3 * a3 + D ** .5) / (8 * M4); best = min(best, a2 * s * s - a3 * s ** 3 + M4 * s ** 4)
        return best
    X = np.stack(np.meshgrid(*[np.arange(M) / M * 2 * np.pi] * 2, indexing='ij'), -1); rng = np.random.default_rng(1); starts = []
    for _ in range(6):
        q = 0
        for k in ((1, 0), (0, 1), (-1, 1)): e = pol(np.array(k) @ A); q = q + .35 * np.real(np.exp(1j * (X @ np.array(k) + rng.uniform(0, 6.3)))[..., None] * np.einsum('aij,i,j->a', B, e, e))
        starts.append(np.append(q.ravel(), 1.))
    mini = lambda v, t, it: minimize(planar, v, args=(t, 1.), jac=True, method='L-BFGS-B', options=dict(maxiter=it, maxcor=15, ftol=1e-15, gtol=1e-8)); v = min((mini(v, 1.5, 300) for v in starts), key=lambda R: R.fun).x; P = {}
    ts = [round(x, 3) for x in np.arange(-1.5, 1.951, .15)] + [1.7, 1.77, 1.82, 1.84, 1.86, 1.88, 1.9, 1.92]; ts = sorted(set(ts), key=lambda t: (t < 1.5, abs(t - 1.5)))
    for up in (True, False):
        w = v
        for t in [t for t in ts if (t >= 1.5) == up]: R = mini(w, t, 250); P[t] = R.fun / M ** 2; w = R.x if R.fun / M ** 2 < -1e-6 or not up else w
    for t in sorted(ts): print('t %6.3f  one-dimensional %.6f  cubic %.6f  planar %.6f' % (t, helix(t, 1.), cubic(t, 1.), min(P[t], 0.)))
    print('RESULT figure_data done')
if __name__ == '__main__': main()
