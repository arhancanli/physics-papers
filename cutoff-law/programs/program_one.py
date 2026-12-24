# Program one.  usage: python program_one.py SOLVER WORKDIR [FIGDIR]   (SOLVER: compiled solver_one.c; WORKDIR: any writable folder; FIGDIR: writes the data of the figures)
# Interval certificate of c*, computed spectra of the zero-range atom, the amplitude of the returning wave.  kappa = 1, I = 1/2, floating point unless stated.
import os, subprocess, sys
import numpy as np
from mpmath import iv, mpf, zeta
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import airy, erf, wofz
EXE, TMP = sys.argv[1], sys.argv[2]
FIG = sys.argv[3] if len(sys.argv) > 3 else None
I = .5

def certificate():
    iv.dps = 25
    def c(a, b):
        t = iv.mpf([a, b]); return 2 * (t * iv.sin(t) + 2 * iv.cos(t) - 2) ** 2 / (t * t - 2 * t * iv.sin(t) + 2 - 2 * iv.cos(t))
    low = c(mpf('4.0857'), mpf('4.0857')).a; top = mpf('3.17315'); st = [(mpf(1) / 2 + mpf(k) / 8, mpf(1) / 2 + mpf(k + 1) / 8) for k in range(316)]; n = 0
    while st:
        a, b = st.pop(); n += 1
        if c(a, b).b < top: continue
        assert b - a > 1e-9; m = (a + b) / 2; st += [(a, m), (m, b)]
    assert low > mpf('3.1731365') and 2 * 44. ** 2 / (39. ** 2 - 1) < 3
    print("CERTIFICATE (interval arithmetic): c* lies in [3.1731365, 3.17315]; boxes", n)

def weights(m):
    V = np.array([[float(q) ** r for q in range(m)] for r in range(m)]); V[0, 0] = 1
    return (np.linalg.solve(V, np.array([-float(zeta(mpf(1) / 2 - r)) for r in range(m)])),
            np.linalg.solve(V, np.array([-0.5 if r == 0 else float(-zeta(-r)) for r in range(m)])))

def solve(al, E, w, s0, s1, h, m=9):
    n = int(round((s1 - s0) / w / h)) + 1; t = np.arange(n) * h; s = s0 + w * t
    x, g = np.polynomial.legendre.leggauss(8); d1 = np.zeros(n - 1); d2 = np.zeros(n - 1)
    for a, b in zip(x, g):
        v = al(s[:-1] + w * h * (a + 1) / 2); d1 += b / 2 * v; d2 += b / 4 * v * v
    P = np.concatenate([[0], np.cumsum(d1)]) * h * E / w; Q = np.concatenate([[0], np.cumsum(d2)]) * h * (E / w) ** 2; A = al(s) * E / w
    u = t.copy(); u[0] = 1; ri = np.exp(1j * np.pi / 4)                       # free evolution of the bound state
    zm = ri * np.sqrt(u / 2) - P / (ri * np.sqrt(2 * u)); zp = ri * np.sqrt(u / 2) + P / (ri * np.sqrt(2 * u)); G = np.exp(1j * P * P / (2 * u) - 1j * Q) / 2
    f0 = G * (wofz(1j * zm) + wofz(1j * zp)); g0 = G * (-wofz(1j * zm) + wofz(1j * zp)) - 1j * A * f0
    a, b = weights(m); fi, fo = os.path.join(TMP, "one.in"), os.path.join(TMP, "one.out")
    with open(fi, "wb") as f:
        for z in (np.array([n, h, 1., m]), a, b, A, P, Q): z.astype(float).tofile(f)
        f0.astype(complex).tofile(f); g0.astype(complex).tofile(f)
    subprocess.run([EXE, fi, fo], check=True); d = np.fromfile(fo, complex); os.remove(fi); os.remove(fo)
    return s, t, d[:n], d[n:]

def spectrum(s, t, y, x, Om, sc=4.4, l=.45):                                # acceleration (the term -E(t) is left out: far below all energies shown)
    b = -2 * np.real(np.conj(y) * x) * np.exp(-(s - sc) ** 2 / (2 * l * l)); h = t[1] - t[0]
    return np.array([abs(np.sum(b * np.exp(1j * o * t)) * h) ** 2 for o in Om])

L = .1
aL = lambda z: np.sin(L * np.logaddexp(0, z / L))
fL = lambda z: np.cos(L * np.logaddexp(0, z / L)) / (1 + np.exp(-z / L))
BB = 2 / np.sqrt(2 * np.pi)
lobes = lambda a, d: (lambda z: a * (1 + erf((z + d) / BB / 2 ** .5)) - (1 + erf(z / BB / 2 ** .5)))

def first_return(s0):
    g = lambda s: np.cos(s0) - np.cos(s) - np.sin(s0) * (s - s0); return brentq(g, np.pi - s0, 2 * np.pi + s0, xtol=1e-14)

def table(tag, S, at):
    print(tag, " ".join("%.2f:%.1f" % z for z in zip(at, np.log10(S))), flush=True)

def curve(name, Om, S, U, lo=.1, hi=6., n=300):                             # largest value in each of n bins
    x = Om / U; e = np.linspace(lo, hi, n + 1)
    with open(os.path.join(FIG, name), "w") as f:
        f.write("x y\n")
        for a, b in zip(e[:-1], e[1:]):
            k = (x >= a) & (x < b); f.write("%.3f %.2f\n" % ((a + b) / 2, np.log10(S[k].max())))

if __name__ == "__main__":
    certificate()
    s, t, y, x = solve(lambda z: 0 * z, .1, .05, 0, 1., .05); print("SOLVER zero field, largest error %.0e" % abs(y - np.exp(1j * t / 2)).max())
    print("CLASSICAL first return at %.3f for the start 0.3134" % first_return(.3134))
    if FIG:
        with open(os.path.join(FIG, "return_energy.dat"), "w") as f:
            f.write("x y\n")
            for b in np.concatenate([np.linspace(.002, 1.5, 120), np.linspace(1.51, 1.5706, 12)]): f.write("%.3f %.4f\n" % (np.degrees(b), 2 * (np.sin(first_return(b)) - np.sin(b)) ** 2))
    # strong field: E = 0.2
    at = (2.5, 2.9, 3.17, 3.4, 3.7, 4., 4.4, 5.)
    for name, al, sa, sb, sc, l, ws in (("COS", aL, -3.4, 6.5, 4.4, .45, (.04, .02)), ("PULSE_A", lobes(.35, 4.5), -11., 3.6, 1.4, .35, (.028,)), ("PULSE_B", lobes(.3, 6.283), -12.8, 3.6, 1.4, .35, (.028,))):
        for w in ws:
            E = .2; U = E * E / 4 / w / w; h = min(.04, .5 / (4.7 * U + 1)); s, t, y, x = solve(al, E, w, sa, sb, h); Om = np.linspace(.05 * U, 6.2 * U, 4000); S = spectrum(s, t, y, x, Om, sc, l)
            q = at + ((4.7,) if name == "PULSE_B" else ()); table("SPECTRUM %s w=%.3f U=%.2f log10 S at Omega/U" % (name, w, U), spectrum(s, t, y, x, [z * U for z in q], sc, l), q)
            if FIG and name == "COS": curve("spectrum_%s_%03d.dat" % (name.lower(), round(1000 * w)), Om, S, U)
    # weak ionisation: exp(-2/(3E)) = w^p
    p = 2.5
    for w in (.04, .02, .01):
        E = 2 / (3 * p * np.log(1 / w)); U = E * E / 4 / w / w; h = min(.05, .6 / (3.2 * U + 1)); s, t, y, x = solve(aL, E, w, -3.4, 8., h)
        Om = np.arange(.05, 7 * U + 4, max(.05, U / 130)); lS = np.log10(spectrum(s, t, y, x, Om)); top = np.median(lS[(Om > 1.6 * U) & (Om < 2.85 * U)])
        print("EDGE p=2.5 w=%.2f E=%.4f U=%.2f plateau %.2f; last energy above plateau minus one decade: %.2f U; survival %.3f" % (w, E, U, top, Om[np.nonzero(lS > top - 1)[0][-1]] / U, abs(y[-1]) ** 2), flush=True)
        if w == .04: print("COMPARE log10 S at Omega=0.8 1.6 4.0 4.8 5.2:", " ".join("%.2f" % z for z in np.log10(spectrum(s, t, y, x, [.8, 1.6, 4., 4.8, 5.2]))))
    # fixed ratio U = 4 I
    for w in (.1, .05, .025):
        E = 2 * w * np.sqrt(2.); U = 2.; s, t, y, x = solve(aL, E, w, -3.4, 8., .05); Om = np.arange(.05, 18, .025); lS = np.log10(spectrum(s, t, y, x, Om)); top = np.median(lS[(Om > 1.6 * U) & (Om < 2.85 * U)])
        print("RATIO U=4I w=%.3f plateau %.2f; last energy above plateau minus one decade: %.2f U" % (w, top, Om[np.nonzero(lS > top - 1)[0][-1]] / U), flush=True)
    # returning wave: X against the leading term v (2 pi i (t-s0))^(-1/2) exp(-i S) phi(s0) B, with phase
    for w in (.02, .01):
        E = 2 / (3 * p * np.log(1 / w)); U = E * E / 4 / w / w; h = min(.05, .6 / (3.2 * U + 1)); s, t, y, x = solve(aL, E, w, -3.4, 4.45, h); out = []
        for sh in (3.4, 3.8, 4.2):
            sel = np.abs(s - sh) < .12; ss, tt = s[sel], t[sel]; g = lambda a, b: quad(aL, a, b, epsabs=1e-13, epsrel=1e-13)[0] - aL(a) * (b - a)
            gr = np.linspace(sh - .12, sh + .12, 25); st = np.polynomial.chebyshev.Chebyshev.fit(gr, [brentq(g, .01, 1.55, args=(q,), xtol=1e-14) for q in gr], 14)(ss)
            v = (aL(st) - aL(ss)) * E / w; i0 = np.argmin(abs(ss - sh)); q1 = quad(lambda z: (aL(z) - aL(st[i0])) ** 2 / 2, st[i0], ss[i0], epsabs=1e-14, epsrel=1e-14)[0] * E * E / w ** 3
            cs = np.polynomial.chebyshev.Chebyshev.fit(tt - tt[i0], v * v / 2, 20).integ(); Sv = q1 + cs(tt - tt[i0]) - cs(0); ts = (st - s[0]) / w
            ph = (np.interp(ts, t, np.real(y * np.exp(-1j * I * t))) + 1j * np.interp(ts, t, np.imag(y * np.exp(-1j * I * t)))) * np.exp(1j * I * ts); z = (2 / (E * fL(st)) ** 2) ** (1 / 3)
            lead = v * np.exp(-1j * Sv) / np.sqrt(2j * np.pi * (tt - ts)) * ph * 2 * np.pi * z * airy(I * z)[0]; W = np.exp(-(ss - sh) ** 2 / (2 * .03 ** 2)); q = np.sum(W * -x[sel] * np.conj(lead)) / np.sum(W * abs(lead) ** 2)
            out.append("%.2f U: %.3f%+.3fi" % (2 * v[i0] ** 2 / (4 * U), q.real, q.imag))
        print("AMPLITUDE p=2.5 w=%.3f U=%.2f true/leading at" % (w, U), "; ".join(out), flush=True)
    print("PROGRAM ONE DONE")
