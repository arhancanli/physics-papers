# Controls: false statements must be rejected, and programs A and B must agree where both give a number. Usage: controls.py
import os, subprocess, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, a_grid as A, b_grid as B
bad = 0
def check(text, ok):
    global bad; bad += not ok; print('%-108s %s' % (text, 'ok' if ok else 'WRONG'))
R = np.array([.45, 1.0, 1.99, 2.5, 7.0, 15.0, 33.0]); q, N, _ = A.fsolve(R)
# 1. a shifted value of q is not accepted by A and is put on the right side by B
n = sum(A.enclose(float(R[i]), float(q[i]*(1+e)), float(N[i])) is not None for e in (1e-9, -1e-9, 1e-5, -1e-5) for i in range(len(R)))
check('1. A: 28 enclosures around values of q that are wrong by 1e-9 or 1e-5 (relative): accepted %d' % n, n == 0)
n = 0
for e in (1e-9, -1e-9, 1e-5, -1e-5):
    u = q*(1+e); v = N+e*q; s = 1 if e > 0 else -1; n += int(((B.testY(u, v)[0] == s) & (B.testX(R, u, -v)[0] == s)).sum())
check('1. B: 28 wrong values of q: placed on the right side of q(R) %d' % n, n == 28)
# 2. both programs enclose the same number
n = 0
for i in range(len(R)):
    a, b = B.enclose(R[i:i+1]); e = A.enclose(float(R[i]), float(q[i]), float(N[i])); n += bool(e[0] < b[0] and e[1] > a[0])
check('2. enclosures of q(R) by A and B overlap at %d of 7 distances' % n, n == 7)
# 3. false signs: every interval must fail
def fails(a, b, step, want, lam=1):
    g = A.grid_from(a, b, lambda r: step); enc, _ = A.make_enclosures(g); f, _ = A.signs(g, enc, want, lam); return len(f), len(g)-2
for a, b, want in ((1.0, 1.2, 1), (3.0, 3.2, -1), (20.0, 20.01, -1)):
    f, n = fails(a, b, (b-a)/10, want); check('3. false claim "F %s 0 on [%g, %g]": %d of %d intervals fail' % ('<' if want < 0 else '>', a, b, f, n), f == n)
# 4. nuclear repulsion 1.1/R instead of 1/R: a second critical point must appear (Proposition 1.3)
from flint import arb
lam = arb('1.1')
for a, b, want in ((1.0, 2.0, -1), (2.6, 3.4, 1), (9.0, 10.0, -1)):
    f, n = fails(a, b, .01, want, lam); check('4. repulsion 1.1/R: F %s 0 on [%g, %g] proved, failures %d of %d' % ('<' if want < 0 else '>', a, b, f, n), f == 0)
f, n = fails(9.0, 10.0, .01, 1, lam); check('4. repulsion 1.1/R: false claim "F > 0 on [9, 10]": %d of %d intervals fail' % (f, n), f == n)
# 5. below the second eigenvalue the coefficients change sign twice; the answer "eigenvalue <= A" must not be given
r, c = B.testY(np.array([9.0]), np.array([-10.0])); check('5. B: testY below two eigenvalues: sign changes %d, answer %d (must not be +1)' % (c[0], r[0]), c[0] == 2 and r[0] != 1)
r, c = B.testX(np.array([20.0]), np.array([110.0]), np.array([-150.0])); check('5. B: testX below two eigenvalues: sign changes %d, answer %d (must not be +1)' % (c[0], r[0]), c[0] == 2 and r[0] != 1)
# 6. the expansion for large R must fail when it is used too early
for prog, arg in (('a_large.py', ('11', '10')), ('a_large.py', ('7', '20')), ('b_large.py', ('7',))):
    o = subprocess.run([sys.executable, '-B', os.path.join(os.path.dirname(os.path.abspath(__file__)), prog), *arg], capture_output=True, text=True)
    check('6. %s %s must not be accepted: %s' % (prog, ' '.join(arg), 'not accepted' if ': OK' not in o.stdout else 'accepted'), ': OK' not in o.stdout)
# 7. near the minimum: F' > 0 is false on [6, 6.2] (F decreases there); gaps that are too large must be refused
import contextlib, io, a_middle as Mi
def middle(a, b, n, gx, gy):
    g = np.linspace(a, b, n+1); q, N, _ = A.fsolve(g); e = [A.enclose(float(g[i]), float(q[i]), float(N[i]), full=True) for i in range(n+1)]; k = 0
    for i in range(n):
        try: k += bool(Mi.box(float(g[i]), float(g[i+1]), e[i], e[i+1], e[i][2], e[i+1][3], arb(gx), arb(gy))[1] > 0)
        except ValueError: pass
    return k
n = middle(6.0, 6.2, 40, '1', '1'); check("7. A: false claim F' > 0 on [6, 6.2]: boxes accepted %d of 40" % n, n == 0)
n = middle(1.997, 1.9975, 2, '6.6', '5.6'); check("7. A: true claim F' > 0 on [1.997, 1.9975]: boxes accepted %d of 2" % n, n == 2)
n = middle(1.997, 1.9975, 2, '7.2', '5.6')+middle(1.997, 1.9975, 2, '6.6', '5.8'); check('7. A: gaps 7.2 (xi) or 5.8 (eta), larger than the true ones: boxes accepted %d of 4' % n, n == 0)
o = io.StringIO()
with contextlib.redirect_stdout(o): B.part_mid(6.0, 6.2, 400)
check("7. B: false claim F' > 0 on [6, 6.2]: %s" % ('refused' if 'bad 400 ' in o.getvalue() else 'NOT refused'), 'bad 400 ' in o.getvalue())
print('RESULT controls', 'OK' if not bad else 'FAIL %d' % bad)
