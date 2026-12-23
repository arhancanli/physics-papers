"""Floating point, no part of any proof: planar mixtures. Only the total mean value of a state is zero. So two patterns with local mean values m1 < 0 < m2 may fill two parts of the plane;
the energy per area of such a mixture is the chord (m2*e(m1) - m1*e(m2))/(m2 - m1), where e(m) is the lowest energy of the uniform state, of layers (24 harmonics) and of hexagonal states (|h|^2 <= 49) with mean value m.
Points: ten points in and near the windows of Theorems B and C, and eight points of the window of Theorem A.  usage: mixtures.py"""
import sys, os, json, itertools
from fractions import Fraction as F
import numpy as np
from scipy.optimize import minimize
class Pattern:
    def __init__(s, kind):
        s.N, s.d = (96, 1) if kind == 'layers' else (36, 2)
        if kind == 'layers': s.O = [np.array([[n], [-n]]) for n in range(1, 25)]; s.n2 = np.arange(1., 25.) ** 2
        else:
            seen = set(); s.O = []
            for h in sorted(itertools.product(range(-8, 9), repeat=2), key=lambda h: h[0] ** 2 + h[0] * h[1] + h[1] ** 2):
                if h in seen or not 0 < h[0] ** 2 + h[0] * h[1] + h[1] ** 2 <= 49: continue
                o = {h}; st = [h]
                while st:
                    a, b = st.pop()
                    for q in ((-b, a + b), (b, a)):
                        if q not in o: o.add(q); st.append(q)
                seen |= o; s.O.append(np.array(sorted(o)))
            s.n2 = np.array([o[0][0] ** 2 + o[0][0] * o[0][1] + o[0][1] ** 2 for o in s.O], float)
        s.sz = np.array([len(o) for o in s.O], float); s.ix = [tuple((o % s.N).T) for o in s.O]
    def val(s, z, k, t, m):          # amplitudes of the stars and squared length of the first star; energy with mean value m, and gradient
        a, g = z[:-1], z[-1]; U = np.zeros((s.N,) * s.d); U[(0,) * s.d] = m
        for x, i in zip(a, s.ix): U[i] = x
        u = np.fft.fftn(U).real; lam = k * (g * s.n2 - 1) ** 2 + t; r = np.fft.ifftn(-u * u / 2 + u ** 3 / 6).real
        return (s.sz * lam * a * a).sum() / 2 + (k + t) * m * m / 2 + np.mean(-u ** 3 / 6 + u ** 4 / 24), np.append(s.sz * (lam * a + np.array([r[i].mean() for i in s.ix])), (s.sz * a * a * k * (g * s.n2 - 1) * s.n2).sum())
    def curve(s, k, t, M, amps):
        out = {m: 9e9 for m in M}
        for sweep in (M, M[::-1]):
            old = None
            for m in sweep:
                starts = [] if old is None else [old]
                if sweep is M: starts += [np.r_[a, np.zeros(len(s.O) - 1), 1.] for a in amps]
                for z in starts:
                    p = np.append(1 / np.sqrt(s.sz * (k * (s.n2 * z[-1] - 1) ** 2 + 2)), .03); r = minimize(lambda q: (lambda v: (v[0], v[1] * p))(s.val(q * p, k, t, m)), z / p, jac=True, method='L-BFGS-B', options=dict(maxiter=500, ftol=1e-14, gtol=1e-9))
                    if r.fun < out[m]: out[m] = r.fun; old = r.x * p
        return out
def main():
    here = os.path.dirname(os.path.abspath(__file__)); c = {}; ok = True
    if os.path.exists(os.path.join(here, 'certificates.json')): c = {(C['kappa'], C['t']): float(F(C['c'])) for C in json.load(open(os.path.join(here, 'certificates.json')))['planar']}
    L, H = Pattern('layers'), Pattern('hexagonal')
    for fam, pts in (('C', (('2', '-1.6'), ('2', '-2.8'), ('4', '-1.6'), ('4', '-1.8'), ('4', '-2.2'), ('4', '-2.84'), ('4', '-3.3'), ('8', '-2'), ('8', '-2.2'), ('8', '-3.2'))), ('A', (('3/5', '.03'), ('3/5', '.1'), ('1', '.03'), ('1', '.12'), ('4', '.03'), ('4', '.12'), ('10', '.065'), ('10', '.115')))):
        for ks, ts in pts:
            k, t = float(F(ks)), float(ts); M = [round(x, 3) for x in (np.arange(-24, 25) * .05 if fam == 'C' else np.arange(-30, 31) * (.02 if k < 2 else .008))]
            el, eh = L.curve(k, t, M, (1., 1.7) if fam == 'C' else (.2, .5)), H.curve(k, t, M, (.5, -.5, .9) if fam == 'C' else (.2, -.2, .4))
            e = {m: min((el[m], 'layers'), (eh[m], 'hexagonal'), ((k + t) * m * m / 2 - m ** 3 / 6 + m ** 4 / 24, 'uniform')) for m in M}
            x, m1, m2 = min(((m2 * e[m1][0] - m1 * e[m2][0]) / (m2 - m1), m1, m2) for m1 in M if m1 < 0 for m2 in M if m2 > 0); x = min(x, e[0.][0]); s = ''
            if fam == 'A' and c: ok &= x > c[ks, ts]; s = ', bound %.5f' % c[ks, ts]
            print('kappa %s t %s: layers %.5f, hexagonal %.5f, lowest mixture %.5f (%s with mean %.3f and %s with mean %.3f)%s' % (ks, ts, el[0.], eh[0.], x, e[m1][1], m1, e[m2][1], m2, s), flush=True)
    print('RESULT mixtures done', 'OK' if ok else 'FAIL')
if __name__ == '__main__': main()
