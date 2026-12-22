"""Controls. Flows known to be unstable must be refused by both programs whatever F is offered; stable neighbours must be accepted.
Candidates F: 'robust' (the generator), 'shifted' (Lyapunov equation shifted by the growth rate, so V > 0 and only the growing direction can
refuse), 'plain' (unshifted Lyapunov equation, indefinite for an unstable flow), 'foreign' (accepted for a stable neighbour)."""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
import numpy as np, scipy.linalg as sl
import program1, program2, generate as G
wrong = 0
def candidates(kind, n, a, R, p, q, rot):
    P = G.fast(kind, n, q+4, rot); ix = np.concatenate([k*(q+4)+np.arange(p) for k in range(P[3])]); M, K = G.ev(P, ix, a, R); D = G.h2(G.ev(P, ix, a, 0.)[1])
    Mi = G.h2(np.linalg.inv(M)); X = Mi@K; g = -np.linalg.eigvals(X).real.min(); out = []
    for sh in (max(g, 0)*1.02+.05*(g > 0), 0.): Y = G.h2(sl.solve_continuous_lyapunov((X+sh*np.eye(len(X))).conj().T, 2*D)); out.append(G.h2(Mi@(Y-M)@Mi))
    return g/R, out
def case(name, kind, n, box, expect, rot=0, shear=1, foreign=None, extra=4):
    global wrong
    program1.SHEAR = program2.SHEAR = Fr(shear); f = [float(Fr(x)) for x in box]; q = G.q_for(kind, n, f[3], 0.35, extra); p = q-4
    g, C = candidates(kind, n, (f[0]+f[1])/2, f[3], p, q, rot); F, mn = G.robust(kind, n, *f, p, q, rot); L = [('robust', F)] if F is not None else []
    if not expect: L += [('shifted', C[0]), ('plain', C[1])]
    if foreign is not None: Z = 0*C[0]; m = min(len(Z), len(foreign)); Z[:m, :m] = foreign[:m, :m]; L.append(('foreign', Z))
    for nm, X in L:
        r = (program1.check(kind, n, box, p, q, X, rot)[:2], program2.check(kind, n, box, p, q, X, rot)[:2]); ok = all(x[0] is expect for x in r); wrong += not ok
        print(f"{'as expected' if ok else 'WRONG'} | {name} | largest growth rate {g:+.3e} | F {nm} | program 1: {'accepted' if r[0][0] else 'refused, '+r[0][1]} | program 2: {'accepted' if r[1][0] else 'refused, '+r[1][1]}", flush=True)
    program1.SHEAR = program2.SHEAR = Fr(1); return F, p, q
t0 = time.time(); a = '51/50'; F0 = None
for R, e in (('5700', True), ('5772', True), ('5773', False), ('6000', False)):
    F, p, q = case('plane Poiseuille, alpha 1.02, Re '+R, 'channel', 0, [a, a, R, R], e, foreign=None if e else F0, extra=12); F0 = F if e else F0
case('pipe in solid-body rotation (unstable)', 'pipe', 1, ['1/4', '1/4', '200', '200'], False, rot=-100)
case('pipe, rotation reversed (stable)', 'pipe', 1, ['1/4', '1/4', '200', '200'], True, rot=100)
for g, e in ((1, True), (-1, True), (3, False), (-3, False), (Fr(-1851, 1000), True), (Fr(-18566, 10000), False)):
    case('pipe, n = 1, alpha 1, Re 1000, shear term times %s' % g, 'pipe', 1, ['1', '1', '1000', '1000'], e, shear=g, extra=6)
F, p, q = case('pipe, n = 1, alpha [0.8,1.2], Re [2500,3000]', 'pipe', 1, ['4/5', '6/5', '2500', '3000'], True)
for nm, bx, change in (('one diagonal entry of F with the wrong sign', None, 'sign'), ('F with a NaN', None, 'nan'), ('F = 0', None, 'zero'), ('same F, Re to 6000', ['4/5', '6/5', '2500', '6000'], None)):
    X = F.copy()
    if change == 'sign': X[0, 0] *= -1
    if change == 'nan': X[0, 0] = np.nan
    if change == 'zero': X *= 0
    b = bx or ['4/5', '6/5', '2500', '3000']; r = program1.check('pipe', 1, b, p, q, X)[:2], program2.check('pipe', 1, b, p, q, X)[:2]; ok = not r[0][0] and not r[1][0]; wrong += not ok
    print('as expected' if ok else 'WRONG', '|', nm, '| program 1: refused,' if not r[0][0] else '| ACCEPTED', r[0][1], '| program 2: refused,' if not r[1][0] else '| ACCEPTED', r[1][1], flush=True)
print('RESULT controls:', 'all as expected' if not wrong else '%d WRONG' % wrong, '%.0f s' % (time.time()-t0)); sys.exit(wrong > 0)
