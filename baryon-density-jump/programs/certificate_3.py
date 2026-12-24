# Certificate of Lemma 5.2, program 3: written separately for a check of the proof, formulas rewritten with x = M^2 + 1; interval arithmetic of mpmath.
import sys
from mpmath import iv, mpf
iv.prec = 70
def bM2(m):
    x = m*m + 1; c = 1 / iv.sqrt(x); g = (-c - iv.log(1 - c)) / c**2
    G = [iv.mpf(3) / 2 * iv.log((x + d) / (x + d - 1)) - 3 * g * d / (x * (x + d)) for d in range(8)]
    z = 1 / (m**3 * iv.exp(sum(G))); a = G[7] / 6; y = z * iv.exp(12 * a); q = 1 - 7 * y
    return (a - y / q - 7 * y**3 / q**2) * m * m, q, G
def cover(A, B, c):
    todo = [(mpf(A), mpf(B))]; n = 0
    while todo:
        l, h = todo.pop(); v, q, _ = bM2(iv.mpf([l, h])); n += 1
        if v.a > c and q.a > 0: continue
        if h - l < 1e-6: print('NOT CERTIFIED near', l); return False
        todo += [(l, (l + h) / 2), ((l + h) / 2, h)]
    print('M in [%g, %g]: M^2 b > %g, %d boxes' % (A, B, c, n)); return True
print('values of M^2 b: ' + '  '.join('%g: %.4f' % (m, float(bM2(iv.mpf(m))[0].mid)) for m in (5, 5.2, 5.4, 5.6, 6, 7, 10, 20, 100, 1000)))
m = iv.mpf(1000); print('M^4 (G_7 - 3/(2M^2)) at M = 1000: %.4f; exact second order of P_0 - P_s: -21.75' % float(((bM2(m)[2][7] - iv.mpf(1.5) / m**2) * m**4).mid))
ok = all([cover(6, 7, iv.mpf('0.02').b), cover(7, 10, iv.mpf('0.04').b), cover(10, 100, iv.mpf('0.1').b)])
print('RESULT certificate 3 ' + ('PASS' if ok else 'FAIL')); sys.exit(not ok)
