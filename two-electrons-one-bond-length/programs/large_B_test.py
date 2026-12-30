# test of large_B.py (floating point, no proof value): the cell bounds of the angular mean of I^2 against a direct quadrature over the angles of I = 1/R - 1/r1B - 1/r2A + 1/r12 at random points of random cells; and the integral over u > R
import sys, numpy as np; from fractions import Fraction as Fr
sys.argv = ['x', sys.argv[1], '14']; sys.path.insert(0, __file__.rsplit('/', 1)[0]); import large_B as T
rng = np.random.default_rng(5); R = 14.; gx, gw = np.polynomial.legendre.leggauss(160); ph = (np.arange(96)+.5)*np.pi/96
def mean(r, s):
    """mean over the two spheres; 1/r12 over the angle phi by the trapezoidal rule"""
    c1, c2 = np.meshgrid(gx, gx, indexing='ij'); w = np.outer(gw, gw)/4; x3, y3 = r*c1, s*c2; a, b = r*np.sqrt(1-c1**2), s*np.sqrt(1-c2**2); I0 = 1/R-1/np.sqrt(a*a+(R-x3)**2)-1/np.sqrt(b*b+(R+y3)**2); t = 0.      # A at 0, B at R e3; electron 2 = B + y
    for f in ph: d = np.sqrt(a*a+b*b-2*a*b*np.cos(f)+(R+y3-x3)**2); t += (w*(I0+1/d)**2).sum()
    return t/len(ph)
n = 400; i = rng.integers(0, 1700, n); j = np.array([rng.integers(max(0, 700-k), 1800-k) for k in i]); keep = (abs(i-700) > 4) & (abs(j-700) > 4) & (i > 3) & (j > 3); i, j = i[keep], j[keep]; M, _ = T.cells(Fr(14), (i, j)); q = []
for a, b, m in zip(i, j, M): r, s = (a+rng.random())/50, (b+rng.random())/50; v = mean(r, s); q.append(m/v)
q = np.array(q); low = i+j < 850; print('%d points: bound / direct mean: smallest %.4f, median %.4f ; for u < 17: smallest %.4f, median %.4f, largest %.2f' % (len(q), q.min(), np.median(q), q[low].min(), np.median(q[low]), q[low].max())); k = np.argsort(q)[:4]; print('smallest at', [(i[m]/50, j[m]/50, round(q[m], 4)) for m in k])
print('RESULT test of the cell bounds:', 'OK' if q.min() > 1-2e-3 else 'FAIL')
