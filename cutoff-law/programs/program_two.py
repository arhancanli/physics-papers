# Program two, written separately from program one.  usage: python program_two.py SOLVER WORKDIR   (SOLVER: compiled solver_two.c)
# Classical part by brute force (all starting velocities, repeated scattering, other pulses); spectra; main term of Theorem 2.3 against the solver.
import os, subprocess, sys
import numpy as np
from mpmath import bernoulli, lu_solve, matrix, mp, mpf
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import airy, erf, wofz
EXE, TMP = sys.argv[1], sys.argv[2]

def pairs(al, a, b, N=2400, sub=4):                       # sup over ALL pairs a <= s' < s <= b of 2 (alpha(s) - mean)^2; start, return, starting velocity
    s = np.linspace(a, b, N * sub + 1); h = s[1] - s[0]; v = al(s)
    F = np.concatenate([[0], np.cumsum((v[1:] + v[:-1]) / 2) * h]); F -= h * h / 12 * (np.gradient(v, h) - np.gradient(v, h)[0])
    s, v, F = s[::sub], v[::sub], F[::sub]; best = (0,)
    for i in range(4, len(s)):
        m = (F[i] - F[:i - 3]) / (s[i] - s[:i - 3]); e = 2 * (v[i] - m) ** 2; j = np.argmax(e)
        if e[j] > best[0]: best = (e[j], s[j], s[i], v[j] - m[j])
    return best

def next_return(s, c, T=6 * np.pi, n=6000):               # velocity sin(z) - c from the start s at the origin
    t = s + np.linspace(1e-3, T, n); X = np.cos(s) - np.cos(t) - c * (t - s); k = np.nonzero(X[1:] * X[:-1] < 0)[0]
    if not len(k): return None
    g = lambda z: np.cos(s) - np.cos(z) - c * (z - s); return brentq(g, t[k[0]], t[k[0] + 1])

def chains():                                             # start at rest; at every encounter the electron passes or is turned back
    cur = [(s, np.sin(s)) for s in np.linspace(.002, np.pi / 2 - .002, 260)] + [(s, np.sin(s)) for s in np.linspace(np.pi / 2 + .002, np.pi - .002, 60)]; rng = np.random.default_rng(1)
    for d in range(1, 5):
        em = dr = 0; new = []
        for s, c in cur:
            q = next_return(s, c)
            if q is None: continue
            v = np.sin(q) - c; cb = 2 * np.sin(q) - c; em = max(em, 2 * v * v); dr = max(dr, 2 * cb * cb); new += [(q, c), (q, cb)]
        print("CHAIN encounter %d: energy at the nucleus at most %.3f U; energy at a distant detector after being turned back there at most %.3f U" % (d, em, dr))
        cur = [new[i] for i in rng.permutation(len(new))[:1500]]

def weights(m=8, q=8):
    mp.dps = 40; V = matrix(m + 1, m + 1); b = matrix(m + 1, 1); W = matrix(q, q); c = matrix(q, 1)
    for r in range(m + 1):
        for j in range(m + 1): V[r, j] = mpf(j) ** r if (j or r) else mpf(1)
        b[r] = mpf(m) ** (mpf(r) + .5) / (r + mpf(.5))
    for r in range(q):
        for j in range(q): W[r, j] = mpf(j) ** r if (j or r) else mpf(1)
        c[r] = -mpf(1) / 2 if r == 0 else bernoulli(r + 1) / (r + 1)
    return np.array([float(z) for z in lu_solve(V, b)]), np.array([float(z) for z in lu_solve(W, c)])

def solve(al, E, w, s0, s1, h, k=1.):
    n = int((s1 - s0) / w / h) + 1; t = np.arange(n) * h; s = s0 + w * t; gx, gw = np.polynomial.legendre.leggauss(6); d1 = np.zeros(n - 1); d2 = np.zeros(n - 1); a0 = al(np.array([s0]))[0]
    for x, g in zip(gx, gw): v = al(s[:-1] + w * h * (1 + x) / 2) - a0; d1 += g / 2 * v; d2 += g / 4 * v * v
    A = (al(s) - a0) * E / w; P = np.concatenate([[0], np.cumsum(d1)]) * h * E / w; Q = np.concatenate([[0], np.cumsum(d2)]) * h * (E / w) ** 2
    u = t.copy(); u[0] = 1; c = 1 / np.sqrt(2j * u); bp = (k - 2 * c * c * P) / (2 * c); bm = (k + 2 * c * c * P) / (2 * c); G = .5 * np.sqrt(k) * np.exp(1j * P * P / 2 / u - 1j * Q)
    f0 = G * (wofz(1j * bp) + wofz(1j * bm)); g0 = -1j * A * f0 + k * G * (wofz(1j * bm) - wofz(1j * bp)); a, cc = weights(); fi, fo = os.path.join(TMP, "two.in"), os.path.join(TMP, "two.out")
    with open(fi, "wb") as f:
        for z in (np.array([n, 8, 8, h, k]), a, cc, A, P, Q): z.astype(float).tofile(f)
        f0.astype(complex).tofile(f); g0.astype(complex).tofile(f)
    subprocess.run([EXE, fi, fo], check=True); z = np.fromfile(fo, complex); os.remove(fi); os.remove(fo); return s, t, z[:n], z[n:]

def spec(s, t, y, x, Om, sc, l, k=1.):
    b = -2 * k * np.real(np.conj(y) * x) * np.exp(-(s - sc) ** 2 / 2 / l ** 2); h = t[1] - t[0]; return np.array([abs(np.sum(b * np.exp(1j * o * t)) * h) ** 2 for o in Om])

L = .1
aL = lambda z: np.sin(L * np.logaddexp(0, z / L)); f = lambda z: np.cos(L * np.logaddexp(0, z / L)) / (1 + np.exp(-z / L)); a_sin = lambda z: 1 - np.cos(L * np.logaddexp(0, z / L))
BB = 2 / np.sqrt(2 * np.pi)
def lobes(a, d): return lambda z: a * (1 + erf((z + d) / BB / 2 ** .5)) - (1 + erf(z / BB / 2 ** .5))

if __name__ == "__main__":
    b = pairs(np.sin, -60, 6.3); print("CLASSICAL cosine field, any starting velocity: largest return energy %.4f U, starting velocity of the maximiser %.3f E/w" % (b[0], b[3]))
    chains()
    print("PHASES cos(s+phase) switched on suddenly at s=0, starts s'>=0, eight phases:", " ".join("%.4f" % pairs(lambda z: np.sin(z + ph) - np.sin(ph), 0, 30., N=3000, sub=3)[0] for ph in np.arange(8) * np.pi / 4))
    print("CONSTANT alpha_L, L=0.1: %.3f; L=0.4: %.3f" % tuple(pairs(lambda z: np.sin(l * np.logaddexp(0, z / l)), -40 * l - 2, 20)[0] for l in (.1, .4)))
    print("CONSTANT sin(wt) switched on at once: all starts after -2000: %.2f; starts after 0: %.4f" % (pairs(a_sin, -2000, 8., N=9000, sub=3)[0], pairs(a_sin, 0., 8., N=4000, sub=3)[0]))
    print("CONSTANT weak half cycle then strong half cycle: a=0.35 d=4.50: %.2f; a=0.30 d=6.28: %.2f" % (pairs(lobes(.35, 4.5), -10.5, 9)[0], pairs(lobes(.3, 6.283), -12.283, 9)[0]))
    for T in (3., 5.):
        o = []
        for ph in np.arange(8) * np.pi / 8:
            s = np.linspace(-7 * T, 7 * T, 60001); g = np.exp(-s * s / 2 / T / T) * np.cos(s + ph); g /= abs(g).max(); a = np.concatenate([[0], np.cumsum((g[1:] + g[:-1]) / 2)]) * (s[1] - s[0]); o.append(pairs(lambda z: np.interp(z, s, a), -7 * T, 7 * T, N=1500, sub=8)[0])
        print("CONSTANT Gaussian pulses exp(-s^2/2T^2)cos(s+phase), T=%.0f, eight phases: from %.2f to %.2f" % (T, min(o), max(o)))
    s, t, y, x = solve(lambda z: 0 * z, .1, .05, 0, 2., .05); print("SOLVER zero field, largest error %.0e" % abs(y - np.exp(1j * t / 2)).max())
    q = (2.5, 2.9, 3.17, 3.4, 3.7, 4., 4.4, 5.)
    for name, al, sa, sb, sc, l, ws in (("COS", aL, -3.4, 6.5, 4.4, .45, (.04, .02)), ("PULSE_A", lobes(.35, 4.5), -11., 3.6, 1.4, .35, (.028,)), ("PULSE_B", lobes(.3, 6.283), -12.8, 3.6, 1.4, .35, (.028,)), ("SIN", a_sin, -1.9, 8., 5.97, .45, (.02,))):
        for w in ws:
            E = .2; U = E * E / 4 / w / w; h = min(.04, .55 / (4.7 * U + 2)); s, t, y, x = solve(al, E, w, sa, sb, h); q1 = q + ((4.7,) if name == "PULSE_B" else (6., 7.8) if name == "SIN" else ())
            print("SPECTRUM %s w=%.3f U=%.2f log10 S at Omega/U" % (name, w, U), " ".join("%.2f:%.1f" % z for z in zip(q1, np.log10(spec(s, t, y, x, [g * U for g in q1], sc, l)))), flush=True)
    # main term: integral of S over an energy interval against 2 pi int |kappa^2 conj(phi) X_1 W|^2 dt over the returns with energies in the interval
    G = lambda a, b: quad(aL, a, b, limit=200)[0] - aL(a) * (b - a); S0 = np.linspace(.04, 1.35, 150); S1 = []
    for b in S0:
        z = np.linspace(b + .2, b + 7, 400); g = [G(b, r) for r in z]; i = [j for j in range(399) if g[j] > 0 >= g[j + 1]]; S1.append(brentq(lambda r: G(b, r), z[i[0]], z[i[0] + 1]) if i else np.nan)
    S1 = np.array(S1); xi = 2 * (aL(S1) - aL(S0)) ** 2; J = (1.7, 2.9); sc, l = 4.4, .45
    for w in (.04, .02, .01):
        E = 2 / (7.5 * np.log(1 / w)); U = E * E / 4 / w / w; s, t, y, x = solve(aL, E, w, -3.4, 7.2, min(.06, .5 / (3.2 * U + 1.5))); Om = np.linspace(J[0] * U, J[1] * U, 4001); I = spec(s, t, y, x, Om, sc, l).sum() * (Om[1] - Om[0])
        if w == .04: print("COMPARE log10 S at Omega=0.8 1.6 4.0 4.8 5.2:", " ".join("%.2f" % z for z in np.log10(spec(s, t, y, x, [.8, 1.6, 4., 4.8, 5.2], sc, l))))
        n2 = lambda r: np.interp(r, s, abs(y) ** 2); E0 = E * f(S0); z = (2 / E0 ** 2) ** (1 / 3); B = 2 * np.pi * z * airy(.5 * z)[0]; m = (xi > J[0]) & (xi < J[1]) & np.isfinite(S1)
        d = np.where(m, 2 * xi * U / (2 * np.pi * (S1 - S0) / w) * B ** 2 * n2(S0) * n2(S1) * np.exp(-(S1 - sc) ** 2 / l ** 2), 0.); T = 2 * np.pi * np.sum((d[1:] + d[:-1]) / 2 * abs(np.diff(S1))) / w
        print("MAIN TERM p=2.5 w=%.2f U=%.2f: integral of S from 1.7 U to 2.9 U over the leading term: %.2f" % (w, U, I / T), flush=True)
    print("PROGRAM TWO DONE")
