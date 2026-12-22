"""Controls for long waves. Damaged certificates and unstable flows must be refused by both programs; good boxes and stable neighbours accepted."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
import numpy as np, scipy.linalg as sl
import long1, long2, long_generate as G
wrong = 0
def verdict(r): return 'accepted' if r[0] else 'refused, '+r[1].split(' least')[0]
def case(name, expect, n, box, p, q, l, g, F):
    global wrong; a, b = long1.check(n, box, p, q, l, g, F), long2.check(n, box, p, q, l, g, F); ok = a[0] == b[0] == expect; wrong += not ok
    print('as expected' if ok else 'WRONG', '|', name, '| program 1:', verdict(a), '| program 2:', verdict(b), flush=True)
def factor(f): long1.SHEAR = Fr(f); long1._C.clear(); long2.SHEAR = float(f); long2._F.clear(); G.CC.clear(); G.SHEARF = float(f)
def least(n, k, A, q=40): M, K = G.ev(n, q, k, A, .1)[:2]; return sl.eigvals(K, M).real.min()          # least damping, -Re(s)
c, X = G.attempt(1, Fr(0), Fr(1, 8), Fr(500), Fr(1000), dict(t=0)); F = G.unpack(X); p, q, l, g = c['p'], c['q'], c['l'], c['g']; box = c['box']; t = 'n = 1, alpha^2 in [0,1/8], alpha Re in [500,1000]: '
case(t+'good certificate', True, 1, box, p, q, l, g, F)
i = np.unravel_index(abs(F).argmax(), F.shape); Y = F.copy(); Y[i] = -F[i]; Y[i[::-1]] = np.conj(Y[i]); case(t+'largest entry of F with the wrong sign', False, 1, box, p, q, l, g, Y)
case(t+'F = 0', False, 1, box, p, q, l, g, 0*F); case(t+'F replaced by its complex conjugate', False, 1, box, p, q, l, g, F.conj()); case(t+'F used at n = 2', False, 2, box, p, q, l, g, F)
Y = F.copy(); Y[0, 0] = np.nan; case(t+'F with an entry that is not a number', False, 1, box, p, q, l, g, Y); case(t+'q = p+5', False, 1, box, p, p+5, l, g, F)
case(t+'same F, alpha Re in [20,10000], q = 60', False, 1, ['0', '1/8', '20', '10000'], p, 60, l, g, F); case(t+'same F, alpha Re in [50000,100000]', False, 1, ['0', '1/8', '50000', '100000'], p, q, l, g, F)
for n in (0, 2):
    c, X = G.attempt(n, Fr(0), Fr(1), Fr(1250), Fr(2500), dict(t=0)); Y = G.unpack(X); b = c['box']; w = f'n = {n}, alpha^2 in [0,1], alpha Re in [1250,2500]: '; a = (c['p'], c['q'], c['l'], c['g'])
    case(w+'good certificate', True, n, b, *a, Y); case(w+'F replaced by its complex conjugate', False, n, b, *a, Y.conj()); case(w+'same F, alpha Re in [5000,10000]', False, n, ['0', '1', '5000', '10000'], *a, Y)
for f, stable in ((Fr(-3, 2), True), (Fr(-2), False)):          # shear term u_r W' multiplied by f; limit problem alpha = 0, n = 1
    factor(f); acc = []
    for g in (.02, .06, .2, .6):
        for p in (24, 34):
            q = max(p+6, 30); Y = G.robust3(1, 990., 1000., 0., 0., p, p+14, g)[0]; Y = np.zeros((2*p, 2*p), complex) if Y is None else Y
            acc.append((long1.check(1, ['0', '0', '990', '1000'], p, q, 12, g, Y)[0], long2.check(1, ['0', '0', '990', '1000'], p, q, 12, g, Y)[0]))
    ok = ((True, True) in acc) if stable else all(x == (False, False) for x in acc); wrong += not ok
    print('as expected' if ok else 'WRONG', '|', f'n = 1, alpha = 0, alpha Re = 1000, shear term times {f}: largest Re s = {-least(1, 1000., 0.):+.2f} | accepted by both programs: {sum(x == (True, True) for x in acc)} of {len(acc)} candidates F', flush=True)
factor(1); print('RESULT long-wave controls:', 'all as expected' if not wrong else '%d WRONG' % wrong); sys.exit(wrong > 0)
