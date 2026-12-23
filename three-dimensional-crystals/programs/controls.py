"""False claims that must be refused, and the reason of the refusal.  usage: controls.py
1. The constant c of a certificate raised by three per cent, at three corners: programs A, B, C must refuse. That they are right to refuse is shown by a point (u, |grad u|^2)
   where the inequality fails, evaluated in exact rational arithmetic with formulas written out separately here.
2. No cubic term (gamma = 0): the comparison must fail in every cell. For t > 0 every state has energy >= 0, and the crystals have positive energy.
   For t < 0 the stripes a*cos(x), a^2 = -8t, have energy -t^2, lower than every multiple of a crystal; the best multiple has energy -(kappa E1 + t E2)^2/(4 S4)."""
import os, sys, json; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
import numpy as np, program_a, program_b, program_c
here = os.path.dirname(os.path.abspath(__file__)); load = lambda n: json.load(open(os.path.join(here, n + '.json'))); cert, X, cells = load('certificates'), load('crystals'), load('cells'); al = True
def exact(C, U, Q):            # left minus right side of the inequality of Lemma 2.1 or 2.2 at a rational point
    kap, t, c, mu, s, ep = (F(C[x]) for x in ('kappa', 't', 'c', 'mu', 's', 'eps')); k = C['k']; u = s * U; g = s * s * Q; W = 1 + ep * (u * u + g)
    def jet(co, s0):           # value, d/du, d/dq
        v = du = dq = F(0)
        for (i, j), a in zip(C['basis'], co):
            a = F(a); m = U ** i * Q ** j; v += a * m / W ** k; du += a * ((i * U ** (i - 1) * Q ** j / s if i else 0) / W ** k - 2 * k * ep * u * m / W ** (k + 1)); dq += a * ((j * U ** i * Q ** (j - 1) / s ** 2 if j else 0) / W ** k - k * ep * m / W ** (k + 1))
        return s0 + v, du, dq
    p, pu, pq = jet(C['a'], 0); R = (kap + t) / 2 * u ** 2 - u ** 3 / 6 + u ** 4 / 24 + mu * u - c + g * pu
    if not C['b']: return R - (kap * u + p + 2 * g * pq) ** 2 / (2 * kap)
    z, zu, zq = jet(C['b'], F(C['s0'])); sg = z + g * zq; assert -kap < sg < 0; return R - (kap * u + p + g * pq + g * zu / 2) ** 2 / (2 * (kap + sg)) - (g * pq - g * zu / 2) ** 2 / (-2 * sg)
for fam, k, t in (('planar', '4', '.03'), ('planar', '10', '.065'), ('layers', '4', '-2.7')):
    C = next(v for v in cert[fam] if (v['kappa'], v['t']) == (k, t)); D = dict(C, c=str(F(C['c']) * F(97, 100)))
    G = [(program_c.raw(D, U, Q)[0], U, Q) for U in np.linspace(-1.5, 2.5, 161) for Q in np.linspace(0, 3, 121)]; _, U, Q = min(G); U, Q = F(round(U * 1000), 1000), F(round(Q * 1000), 1000); bad, good = exact(D, U, Q), exact(C, U, Q)
    r = [m.check(D) for m in (program_a, program_b, program_c)]; ok = bad < 0 < good and not any(g for g, _ in r) and 'NEGATIVE' in r[0][1] and 'corner<=0' in r[1][1] and 'inequality fails' in r[2][1]; al &= ok
    print('raised constant, %s kappa %s t %s: %s' % (fam, k, t, 'REFUSED by A, B, C' if ok else 'PROBLEM')); print('   at U = %s, Q = %s the difference is %.2e, with the true constant %.2e' % (U, Q, bad, good)); print('   A: %s | B: %s | C: %s' % tuple(next(x for x in m.split(';') if w in x).strip() for (_, m), w in zip(r, ('NEGATIVE', 'corner<=0', 'fails'))), flush=True)
n = 0
for z in cells:
    a, b = program_a.energy(X[z['crystal']]), program_c.energy(X[z['crystal']]); ok = a == b; low = []
    for kt in z['corners']:
        k, t = map(F, kt); two = k * a[0] + t * a[1]; low.append(two + a[3] if t > 0 else -two * two / (4 * a[3]) + t * t); ok &= low[-1] > 0; n += 1
    al &= ok; print('no cubic term, %s: %s, smallest %s %.3e' % (z['crystal'], 'REFUSED' if ok else 'PROBLEM', 'energy' if z['theorem'] == 'A' else 'distance to the stripes', min(low)))
print('RESULT controls, 3 raised constants and %d corners without cubic term' % n, 'OK' if al else 'FAIL')
