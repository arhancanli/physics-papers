"""False claims of the second kind that must be refused, and the reason of the refusal.  usage: controls_gyroid.py
1. The constant c raised by 1/50 at five corners, one for each kappa. The change is put into the Gram entry of the monomial 1, so that the polynomial identity stays true; programs D, E and F must refuse because the matrix is no longer
   positive definite. That they are right is shown by an explicit layered state v = m + sum a_n cos(n sqrt(g) x) with rational a_n, m, g: in exact arithmetic e(v) + mu m is below the raised constant (and above the true one).
2. Small changes of one certificate: c + 10^-9, sign of mu, kappa + 10^-6, one coefficient of the field, one Gram entry. All three programs must refuse.
3. No cubic term: at all 64 corners of the 16 cells the best multiple of the gyroid has more energy than the layers a cos x, a^2 = -8t, whose energy is -t^2."""
import os, sys, json, copy; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
import numpy as np
from scipy.optimize import minimize
import program_d, program_e, program_f
here = os.path.dirname(os.path.abspath(__file__)); load = lambda n: json.load(open(os.path.join(here, n + '.json'))); D = load('certificates-2'); al = True; P3 = (program_d, program_e, program_f); one = D['blocks'][0]['monomials'].index([0] * 14)
def layer(k, t, mu):                  # floating-point minimum over layers with free period and free mean, rounded; exact value of e + mu m
    x = 2 * np.pi * np.arange(64) / 64; C = np.array([np.cos(n * x) for n in range(1, 9)]); n2 = np.arange(1, 9) ** 2
    def E(z): u = z[0] + z[2:] @ C; return k / 2 * (z[0] ** 2 + sum(z[2:] ** 2 * (1 - z[1] * n2) ** 2) / 2) + np.mean(t * u * u / 2 - u ** 3 / 6 + u ** 4 / 24) + mu * z[0]
    z = min((minimize(E, [.4, 1., a] + [0] * 7, method='BFGS') for a in (2., 2.6)), key=lambda r: r.fun).x; q = [int(round(a * 10 ** 4)) for a in z[2:]]; m = int(round(z[0] * 10 ** 4))
    T = dict(den=20000, g=str(F(round(z[1] * 10 ** 4), 10 ** 4)), coef=[[[0, 0, 0], 2 * m]] + [[[s * n, 0, 0], a] for n, a in enumerate(q, 1) for s in (1, -1)]); e = program_d.energy(T); return lambda K, TT, M: K * e[0] + TT * e[1] - e[2] + e[3] + M * F(m, 10 ** 4), m / 1e4
for kt in (('3', '-41/20'), ('7/2', '-17/8'), ('4', '-11/5'), ('9/2', '-91/40'), ('5', '-23/10')):
    C = next(x for x in D['certificates'] if (x['kappa'], x['t']) == kt); B = copy.deepcopy(C); B['c'] = str(F(C['c']) + F(1, 50)); B['gram'][0][one][one] = str(F(C['gram'][0][one][one]) - F(1, 50)); r = [p.check(B, D) for p in P3]; k, t, mu = F(C['kappa']), F(C['t']), F(C['mu'])
    f, m = layer(float(k), float(t), float(mu)); e = f(k, t, mu); ok = not any(x for x, _ in r) and all('not positive definite' in s and 'identity fails' not in s for _, s in r) and F(C['c']) <= e < F(B['c']); al &= ok
    print('raised constant, kappa %s t %s: %s; layered state with mean %.4f has e + mu m = %.5f, certified %.5f, raised %.5f' % (*kt, 'REFUSED by D, E, F' if ok else 'PROBLEM', m, float(e), float(F(C['c'])), float(F(B['c']))), flush=True)
C = next(x for x in D['certificates'] if (x['kappa'], x['t']) == ('4', '-11/5'))
def change(what, f):
    global al; B = copy.deepcopy(C); f(B); r = [p.check(B, D) for p in P3]; ok = not any(x for x, _ in r); al &= ok; print('%s: %s | %s' % (what, 'REFUSED by D, E, F' if ok else 'PROBLEM', ' | '.join(s for _, s in r)), flush=True)
change('c + 10^-9', lambda B: B.update(c=str(F(B['c']) + F(1, 10 ** 9)))); change('-mu instead of mu', lambda B: B.update(mu=str(-F(B['mu'])))); change('kappa + 10^-6', lambda B: B.update(kappa=str(F(B['kappa']) + F(1, 10 ** 6))))
change('one coefficient of the field times 1 + 10^-9', lambda B: B['field'].__setitem__(5, str(F(B['field'][5]) * (1 + F(1, 10 ** 9))))); change('one Gram entry + 2^-70', lambda B: B['gram'][2][3].__setitem__(1, str(F(B['gram'][2][3][1]) + F(1, 2 ** 70))))
X = load('gyroids'); n = 0; low = []
for z in load('cells-2'):
    a = program_d.energy(X[z['crystal']])
    for k, t in z['corners']: two = F(k) * a[0] + F(t) * a[1]; low.append(F(t) ** 2 - two * two / (4 * a[3])); n += 1
ok = min(low) > 0; al &= ok; print('no cubic term, %d corners: %s, smallest distance to the layers %.3f' % (n, 'REFUSED' if ok else 'PROBLEM', min(low))); print('RESULT controls_gyroid, 5 raised constants, 5 small changes and %d corners without cubic term' % n, 'OK' if al else 'FAIL')
