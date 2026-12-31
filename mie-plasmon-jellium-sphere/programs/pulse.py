"""Theorem 2: two interacting electrons on a line in the potential of the ball, kicked and driven, by split steps."""
import numpy as np
from common import test, control, end, peak
R = 3.; N = 2; w = (N / R ** 3) ** .5; n = 320; L = 80.; h = L / n; x = (np.arange(n) - n // 2) * h; k = 2 * np.pi * np.fft.fftfreq(n, h); X, Y = np.meshgrid(x, x, indexing='ij'); KX, KY = np.meshgrid(k, k, indexing='ij')
def grad(z): a = np.abs(z); return np.where(a <= R, w * w * z, N * np.sign(z) / np.maximum(a, R) ** 2)
def V(z): a = np.abs(z); return np.where(a <= R, -(N / (2 * R ** 3)) * (3 * R * R - z * z), -N / np.maximum(a, R))
def run(harmonic, dt=.01, steps=1200, kick=.25, tilt=.1):
    W = (.5 * w * w * (X ** 2 + Y ** 2) if harmonic else V(X) + V(Y)) + np.exp(-np.abs(X - Y)); q = np.exp(-((X - 1.) ** 2 + (Y + .4) ** 2) / 2.4 + 1j * tilt * (X + Y)) * (1 + .3 * np.tanh(X * Y)); q = q / np.sqrt((abs(q) ** 2).sum()); q = (q + q.T); q /= np.sqrt((abs(q) ** 2).sum())
    T = np.exp(-.5j * dt * (KX ** 2 + KY ** 2)); G = lambda z: w * w * z - (w * w * z if harmonic else grad(z)); t = np.arange(steps + 1) * dt; om = 1.1 * w; Ef = .06 * np.sin(om * t); rec = []
    def obs(q):
        p = abs(q) ** 2; F = abs(np.fft.fft2(q)) ** 2; F /= F.sum(); return (p * (X + Y)).sum() / N, (F * (KX + KY)).sum() / N, (p * (G(X) + G(Y))).sum() / N, (F * (KX ** 2 + KY ** 2)).sum() / 2 + (p * W).sum(), (p * ((abs(X) > R) * 1. + (abs(Y) > R))).sum() / N, (F * (KX ** 2 + KY ** 2)).sum() / 2 / N
    o0 = obs(q); q = q * np.exp(1j * kick * (X + Y)); rec.append(obs(q))
    for i in range(steps):
        e = .5 * (Ef[i] + Ef[i + 1]); D = np.exp(-.5j * dt * (W - e * (X + Y))); q = D * np.fft.ifft2(T * np.fft.fft2(D * q)); rec.append(obs(q))
    return t, Ef, kick, o0, np.array(rec)
def formula(t, Ef, kick, o0, ww):        # driven oscillator of Theorem 2, started with x(0), v(0), mean acceleration c
    c = o0[2] - w * w * o0[0]; dt = t[1] - t[0]; f = np.convolve(np.sin(ww * t), Ef)[: len(t)] * dt - .5 * dt * (np.sin(ww * t) * Ef[0]); return (o0[1] + kick) * np.sin(ww * t) / ww + c * (1 - np.cos(ww * t)) / ww ** 2 + f / ww
def absorbed(t, Ef, kick, ww): dt = t[1] - t[0]; return .5 * abs(kick + np.trapezoid(np.exp(1j * ww * t) * Ef, dx=dt)) ** 2
t, Ef, kick, o0, r = run(False); d = r[:, 0] - o0[0] - formula(t, Ef, kick, o0, w); dt = t[1] - t[0]; g = r[:, 2] - o0[2]
v = np.convolve(np.sin(w * t), g)[: len(t)] * dt / w; test('motion with the force change put in', abs(d - v).max() < 1e-2, 'largest error %.1e of a displacement of %.2f' % (abs(d - v).max(), abs(r[:, 0] - o0[0]).max()))
nb = np.maximum.accumulate(r[:, 4]); Tb = np.maximum.accumulate(r[:, 5]); B = t ** 2 / (2 * w) * 3 * w * w * np.sqrt(2 * Tb * nb); test('bound on r(t)', (abs(d) <= B + 1e-6).all(), 'at the end |r| = %.3f, bound %.1f, share outside up to %.3f' % (abs(d[-1]), B[-1], nb[-1]))
control('motion without the force change', abs(d).max() < 1e-2, 'error %.3f' % abs(d).max())
t, Ef, kick, o0, r = run(True); d = r[:, 0] - o0[0] - formula(t, Ef, kick, o0, w); test('harmonic well: exact motion', abs(d).max() < 2e-3, '%.1e' % abs(d).max())
da = (r[-1, 3] - o0[3]) / N; c0 = o0[2] - w * w * o0[0]; cross = o0[1] * (kick + np.trapezoid(np.cos(w * t) * Ef, dx=dt)) + c0 / w * np.trapezoid(np.sin(w * t) * Ef, dx=dt)
test('harmonic well: absorbed energy', abs(da - cross - absorbed(t, Ef, kick, w)) < 2e-3, 'per electron %.5f, formula %.5f' % (da - cross, absorbed(t, Ef, kick, w))); control('absorbed energy at .8 w', abs(da - cross - absorbed(t, Ef, kick, .8 * w)) < 2e-3)
end()
