"""Floating point, no part of any proof: tries to find planar states below the certified bounds. Eight points of the window of Theorem A, cells of free shape and size, random starts, 112 pairs of Fourier modes.  usage: search_planar.py [RUNS]"""
import sys, os, json; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
import numpy as np
from scipy.optimize import minimize
from program_a import energy
class Cell:
    def __init__(s, M, N, kap, t): r = np.arange(-M, M + 1); H = np.stack(np.meshgrid(r, r, indexing='ij'), -1).reshape(-1, 2); s.H = H[len(H) // 2 + 1:]; s.n = len(s.H); s.N, s.kap, s.t = N, kap, t; s.area = (.08, 1.1) if M == 7 else (.05, .25); s.i = tuple((s.H % N).T); s.j = tuple((-s.H % N).T)
    def val(s, z):
        a = (z[:s.n] + 1j * z[s.n:2 * s.n]) * s.pr; G = z[2 * s.n:].reshape(2, 2); k = s.H @ G.T; k2 = (k * k).sum(1); U = np.zeros((s.N, s.N), complex); U[s.i] = a; U[s.j] = a.conj(); u = np.fft.ifft2(U).real * s.N ** 2
        w = s.kap * (k2 - 1) ** 2 + s.t; g = np.fft.fft2(-u * u / 2 + u ** 3 / 6) / s.N ** 2; ga = 2 * (w * a + g[s.i]) * s.pr; gG = ((4 * s.kap * (k2 - 1) * abs(a) ** 2)[:, None, None] * k[:, :, None] * s.H[:, None, :]).sum(0)
        return (w * abs(a) ** 2).sum() + np.mean(-u ** 3 / 6 + u ** 4 / 24), np.concatenate([ga.real, ga.imag, gG.ravel()])
    def run(s, rng, amp, hexagonal):
        ar = rng.uniform(*s.area); th = rng.uniform(.6, 2.4); rt = np.exp(rng.uniform(-.6, .6)); G = np.array([[1, .5], [0, np.sqrt(.75)]]) if hexagonal else np.sqrt(ar / np.sin(th)) * np.array([[rt, np.cos(th) / rt], [0, np.sin(th) / rt]])
        k2 = ((s.H @ G.T) ** 2).sum(1); a = (rng.normal(size=s.n) + 1j * rng.normal(size=s.n)) * np.exp(-4 * (k2 - 1) ** 2); a *= amp / np.sqrt((abs(a) ** 2).sum() * 2 + 1e-30)
        if hexagonal: a = np.where(abs(k2 - 1) < 1e-6, amp / np.sqrt(6), 0) + a * .02
        s.pr = 1 / np.sqrt(s.kap * (k2 - 1) ** 2 + 1.); r = minimize(s.val, np.concatenate([(a / s.pr).real, (a / s.pr).imag, G.ravel()]), jac=True, method='L-BFGS-B', options=dict(maxiter=600, maxfun=900, ftol=1e-13, gtol=1e-8)); return r.fun, abs(np.linalg.det(r.x[2 * s.n:].reshape(2, 2)))
here = os.path.dirname(os.path.abspath(__file__)); load = lambda n: json.load(open(os.path.join(here, n + '.json'))); runs = int(sys.argv[1]) if len(sys.argv) > 1 else 150; X = load('crystals'); c = {(C['kappa'], C['t']): float(F(C['c'])) for C in load('certificates')['planar']}
E = [tuple(map(float, energy(X[z['crystal']]))) + (z['all_larger_kappa'],) for z in load('cells') if z['theorem'] == 'A']; rng = np.random.default_rng(1); ok = True
for ks, ts in (('3/5', '.03'), ('3/5', '.1'), ('1', '.03'), ('1', '.12'), ('4', '.03'), ('4', '.12'), ('10', '.065'), ('10', '.115')):
    k, t = float(F(ks)), float(ts); s = Cell(7, 30, k, t); hx = min(s.run(rng, a, True)[0] for a in (.5, 1.)); R = [s.run(rng, rng.uniform(.3, 1.2), False) for _ in range(runs)]; m, d = min(R); cr = min(x[0] * k + x[1] * t - x[2] + x[3] for x in E)
    ok &= c[ks, ts] < min(m, hx) and cr < min(m, hx)
    print('kappa %s t %s: %d runs, hexagonal %.5f, lowest planar %.5f, area of the reciprocal cell %.3f, best crystal of the paper %.5f%s' % (ks, ts, runs, min(hx, 0.), min(m, hx), d, cr, ', bound %.5f' % c[ks, ts]), flush=True)
print('RESULT search_planar, no planar state below a bound or a crystal', 'OK' if ok else 'FAIL')
