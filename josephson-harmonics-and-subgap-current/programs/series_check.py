#!/usr/bin/env python3
"""series_check.py OUT.json : exact coefficients, an exact certificate, and random sets of transmissions.
Harmonics here are phase integrals of the energy of a channel; transport_check.py uses Matsubara integrals instead."""
import sys, json, resource
from fractions import Fraction as Fr
from math import comb, pi
import numpy as np
bad = []
def say(ok, text):
    print(('PASS ' if ok else 'FAIL ') + text, flush=True)
    if not ok: bad.append(text)
def peak():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform == 'darwin' else 2**10)
    if m > 280: print('FAIL memory', m); sys.exit(3)
    return m
# 1. coefficients: f_m(t) = sum_n c(m,n) t^(n-1), c(m,n) = 2 a_n C(2n,n-m)/4^n, sqrt(1-u) = 1 - sum a_n u^n; h(t) = 2t/(2-t)^2 = sum_n (n-1)/2^(n-1) t^(n-1)
N = 300; a = {1: Fr(1, 2)}
for n in range(1, N): a[n+1] = a[n]*Fr(2*n-1, 2*n+2)
c = lambda m, n: 2*a[n]*comb(2*n, n-m)/Fr(4)**n if n >= m else Fr(0)
c2 = {n: c(2, n) for n in range(2, N+1)}; hn = {n: Fr(n-1, 2**(n-1)) for n in range(2, N+1)}
KP = 2/(15*pi); F1, F2 = 4/(3*pi), 4/(15*pi); k4 = (F1-.25)/F2
say(all(c2[n]/c(1, n) == Fr(n-1, n+2) for n in range(2, N+1)), 'ratio of the coefficients of f_2 and f_1 is (n-1)/(n+2), n = 2..300 (exact)')
say(all((c2[n+1]/hn[n+1])/(c2[n]/hn[n]) == Fr(4*n*n-1, 2*n*(n+3)) for n in range(2, N)), 'neighbours of c_n/h_n differ by the factor (4n^2-1)/(2n(n+3)) (exact)')
say(all(float(c2[n]/hn[n]) < KP for n in range(2, 8)) and all(float(c2[n]/hn[n]) > KP for n in range(8, N+1)), 'c_n/h_n below 2/(15 pi) for n = 2..7 and above it from n = 8: one change of sign')
# 2. exact certificate of the floor: p(t) = (2-t)^2/2 * sum_{n=2}^{14} c_n t^(n-2) - kappa > 0 on [0,1], Bernstein coefficients on 64 pieces
def floor_certificate(kappa, pieces=64, top=14):
    p = [Fr(0)]*(top+1)
    for n in range(2, top+1):
        for j, w in ((0, 2), (1, -2), (2, Fr(1, 2))): p[n-2+j] += c2[n]*w
    p[0] -= kappa; d = len(p)-1; low = None
    for s in range(pieces):
        x, w = Fr(s, pieces), Fr(1, pieces)
        q = [sum(p[i]*comb(i, j)*x**(i-j) for i in range(j, d+1))*w**j for j in range(d+1)]
        b = min(sum(Fr(comb(i, j), comb(d, j))*q[j] for j in range(i+1)) for i in range(d+1)); low = b if low is None else min(low, b)
    return low
v = floor_certificate(Fr(277, 10000)); say(v > 0, 'exact certificate: |E_2| >= .0277 Delta (h/2e^2) G_A for every channel (smallest Bernstein coefficient %.2e)' % float(v))
v = floor_certificate(Fr(279, 10000)); say(v < 0, 'control: .0279 is refused')
# 3. harmonics as phase integrals
x, w = np.polynomial.legendre.leggauss(320); s = (x+1)/2; PH = pi*(1-s*s); W = w/2*2*pi*s*2/pi; C1, C2, S2 = np.cos(PH)*W, np.cos(2*PH)*W, np.sin(PH/2)**2
def harm(t):
    t = np.asarray(t, float); o1, o2 = np.empty(t.size), np.empty(t.size)
    for i in range(0, t.size, 4000):
        r = -t[i:i+4000, None]*S2; r = r/(1+np.sqrt(1+r)); o1[i:i+4000] = r@C1; o2[i:i+4000] = -(r@C2)
    return o1, o2
e1, e2 = harm([1., 1e-3]); say(abs(e1[0]-F1) < 1e-9 and abs(e2[0]-F2) < 1e-9 and abs(e1[1]/1e-3-.25) < 1e-4 and abs(e2[1]/1e-6-1/64) < 2e-5, 'closed forms: open channel 4/(3 pi), 4/(15 pi); weak channel t/4, t^2/64')
t = np.linspace(1e-4, 1, 20001); e1, e2 = harm(t); kap = e2/(2*t**2/(2-t)**2); i = kap.argmin()
print('     kappa(t): at 0 %.5f, smallest %.6f at t = %.3f, at 1 %.6f' % (1/32, kap[i], t[i], kap[-1]))
# 4. random sets
rng = np.random.default_rng(20270101); S = 30000; M = rng.integers(1, 13, S); idx = np.repeat(np.arange(S), M); n = idx.size; kind = rng.integers(0, 4, S)[idx]
u = rng.uniform(0, 1, n); t = np.choose(kind, [10**(-5*u), u, np.where(u < .3, 1-1e-3*u, 1e-3*u), 1/np.cosh(8*u)**2]); t = np.clip(t, 1e-5, 1)
e1, e2 = harm(t); add = lambda y: np.bincount(idx, y, S); g, E1, E2, A, q = add(t), add(e1), add(e2), add(2*t**2/(2-t)**2), add(t*t); rho, r, X = A/g, E2/E1, q/g; fx = harm(X)
up = F2/2*rho/(.25+k4*F2/2*rho); lo = .0277*rho/(.25+4*.0277*rho); eps = 1e-6
say(((E2 <= KP*A*(1+eps)) & (E2 >= .0277*A*(1-eps))).all(), '30000 random sets: .0277 <= |E_2|/(Delta (h/2e^2) G_A) <= .04244; found %.5f to %.5f' % ((E2/A).min(), (E2/A).max()))
say(((r <= up*(1+eps)) & (r >= lo*(1-eps))).all(), 'the same as a fraction of E_1; closest to the ceiling %.4f' % (r/up).max())
cn = X*F2/((1-X)*.25+X*F1); say(((r <= cn*(1+eps)) & (r >= fx[1]/fx[0]*(1-eps))).all(), 'noise window; closest %.4f and %.4f' % ((r/cn).max(), (r/(fx[1]/fx[0])).min()))
y = 4*E1/g; say(((y >= 1/(1-k4*r)*(1-eps)) & (y <= 1/(1-4*r)*(1+eps))).all(), 'critical current window')
say((E2 > .94*KP*A).any(), 'control: a ceiling lowered by 6 per cent is broken by %d sets' % (E2 > .94*KP*A).sum()); say((r > .97*up).any() and (E2 < .0285*A).any(), 'control: ceiling as a fraction times .97 and floor .0285 are broken')
# 5. numbers of the paper (Delta = 190 micro-eV)
e, h = 1.602176634e-19, 6.62607015e-34; D = 190e-6*e/h/1e9; G0 = 2*e*e/h*1e6; L = (.0120, .0233)
print('     Delta/h = %.2f GHz, 2e^2/h = %.2f microsiemens; per microsiemens of G_A: %.1f to %.1f MHz of |E_2|/h; per nA at 1.2 Delta/e: %.1f to %.1f MHz' % (D, G0, .0277*D/G0*1e3, KP*D/G0*1e3, L[0]/(2*e)*1e-15, L[1]/(2*e)*1e-15))
for p in (.1, .3, 1, 2.4, 5):
    r = p/100; X = .25*r/(F2-r*(F1-.25)); print('     harmonic %.1f per cent: I(1.2 Delta/e)/(G_N Delta/e) %.4f to %.4f' % (p, r/(4*(1-k4*r)*L[1]), r/(4*(1-4*r)*L[0]))); print('     harmonic %.1f per cent: G_A/G_N %.4f to %.4f ; F at most %.4f ; E_J1/E_AB %.4f to %.4f' % (p, r/(2*F2-2*k4*F2*r), r/(4*.0277-16*.0277*r), 1-X, 1/(1-k4*r), 1/(1-4*r)))
for name, E, r in (('KIT', 21.997, .026), ('KIT-CD2', 20.383, .010), ('KIT-CD3', 13.225, .013), ('ENS', 21.811, .014), ('KIT-CD3, 2.4 per cent', 13.225, .024), ('.1 per cent at 20 GHz', 20., .001)):
    Q = E*r; print('     %s: E_1/h %.1f GHz, r %.1f per cent, |E_2|/h %.0f MHz: G_A %.2f to %.2f microsiemens, I(1.2 Delta/e) %.2f to %.2f nA ; inductance alone %.3f nH' % (name, E, 100*r, 1e3*Q, Q/D/KP*G0, Q/D/.0277*G0, 2*e*Q*1e18/L[1], 2*e*Q*1e18/L[0], 4*r*(2.067833848e-15/(2*pi))**2/(h*E*1e9)*1e9))
json.dump({'kt': np.linspace(1e-4, 1, 20001)[::100].tolist(), 'kap': kap[::100].tolist(), 'rho': rho[:3000].tolist(), 'r': (E2/E1)[:3000].tolist()}, open(sys.argv[1], 'w'))
print('     peak memory %d MB' % peak()); print('RESULT series_check ' + ('PASSED' if not bad else 'FAILED')); sys.exit(1 if bad else 0)
