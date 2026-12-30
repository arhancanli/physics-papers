# The field of both programs against a DIRECT Biot-Savart sum, before (y < 0), at and behind the front conductor.  usage: python3 -I -B field_check.py PATH_OF_loop2
# Direct: Gauss-Legendre quadrature over the four sides of k t x r/|r|^3, together with its Taylor coefficients up to third order (jets of the integrand; no closed formula, no finite differences).
# Test: on random cells the direct values of B, |B|, n = B/|B| and all derivatives up to order 3 at the centre and at three random points must lie inside the enclosures of loop1.py and loop2.cpp.
# Control: the closed formula with the sign of the two ends exchanged for y < 0 ("loop2 fieldold") must fail.
import os, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from guard import guard, rss; guard()
import numpy as np, loop1
from jets import mul, power, shapes
T = loop1.T3; L = loop1.magnet(); a, h, Lam, k = L['a'], L['h'], L['Lam'], L['k']; rng = np.random.default_rng(20261230); ax = range(3)
gx, gw = np.polynomial.legendre.leggauss(20)
def direct(X):
    """Taylor coefficients (3, 20, n) of B at the points X (3, n)"""
    P = np.array([(a, 0, 0), (a, Lam, 0), (-a, Lam, 0), (-a, 0, 0)], float); out = np.zeros((3, 20, X.shape[1]))
    for m in range(4):
        A, C = P[m], P[(m+1) % 4]; l = np.linalg.norm(C-A); t = (C-A)/l; n = max(8, int(np.ceil(l/.5))); e = np.linspace(0, l, n+1); s = ((e[:-1]+e[1:])/2+np.outer(gx, np.diff(e)/2)).ravel(); w = np.outer(gw, np.diff(e)/2).ravel()
        for i0 in range(0, X.shape[1], 8):
            x = X[:, i0:i0+8]; r = np.zeros((3, 20, x.shape[1], s.size))
            for i in ax: r[i, 0] = x[i][:, None]-A[i]-t[i]*s; q = [0, 0, 0]; q[i] = 1; r[i, T.I[tuple(q)]] = 1
            f = power(mul(r[0], r[0])+mul(r[1], r[1])+mul(r[2], r[2]), -1.5)
            for i in ax: j, g = (i+1) % 3, (i+2) % 3; out[i, :, i0:i0+8] += k*((mul(t[j]*r[g]-t[g]*r[j], f))*w).sum(-1)
    return out
# ---- cells: 60 before the loop, 40 around the front conductor, 40 between the long wires
N = [60, 40, 40]; y = np.concatenate([-np.exp(rng.uniform(np.log(3), np.log(88), N[0])), rng.uniform(-3, 3, N[1]), rng.uniform(3, 35, N[2])]); n = y.size
lo = np.stack([rng.uniform(0, .25, n), y, h+rng.uniform(-.3, .5, n)]); size1 = np.stack([np.full(n, .10), np.where(y < 0, np.minimum(2, np.maximum(.1, .05*abs(y))), np.where(y < 6, .1, .25)), np.full(n, .08)]); size2 = np.stack([np.full(n, .05), np.where(y < 0, np.minimum(.3, np.maximum(.05, .007*abs(y))), np.where(y < 6, .05, .15)), np.full(n, .04)])
def points(size): return [lo+size/2]+[lo+size*rng.uniform(0, 1, (3, n)) for _ in range(3)]
def judge(name, B, S, cells, quiet=False):
    """cells = (Bl, Bh, dict of bounds); returns the number of violated enclosures and the largest ratio value/bound per kind"""
    Bl, Bh, g = cells; bad = 0; worst = {}; tight = []
    for b, s in zip(B, S):
        eps = 1e-11*np.maximum(1, abs(b)) ; bad += int((b < Bl-eps).sum()+(b > Bh+eps).sum()); bad += int((s['b'] < g['b0']*(1-1e-11)).sum()+(s['b'] > g['b1']*(1+1e-11)).sum())
        for q in ('r1', 'r2', 'r3', 's1', 's2', 's3'): v = s[q]; bad += int((v > g[q]*(1+1e-9)+1e-10).sum()); worst[q] = max(worst.get(q, 0), float((v/np.maximum(g[q], 1e-9)).max()))
        tight.append(np.max(np.maximum(b-Bh, Bl-b)[:, 0], axis=0))
    t = np.max(tight, axis=0); f = [int((t[s] > 1e-11).sum()) for s in (y < -3, abs(y) <= 3, y > 3)]
    print('%-34s %d cells x 4 points: %d violations; cells with B outside its enclosure: y < -3 mm: %d of %d, |y| < 3 mm: %d of %d, y > 3 mm: %d of %d; largest value/bound %s' % (name, n, bad, f[0], N[0], f[1], N[1], f[2], N[2], ' '.join('%s %.2f' % q for q in worst.items()))); return bad
def program1():
    hi = lo+size1; B, be, nn, bad = loop1.enclose(lo, hi, L); g = loop1.geometry(lo, hi, L); assert not bad.any(); return np.stack([q.l for q in B]), np.stack([q.h for q in B]), g
def program2(mode):
    hi = lo+size2; txt = '\n'.join(' '.join('%.17g' % v for v in (lo[0, i], hi[0, i], lo[1, i], hi[1, i], lo[2, i], hi[2, i])) for i in range(n)); r = subprocess.run([sys.argv[1], mode], input=txt, capture_output=True, text=True).stdout
    v = np.array([[float(x) for x in l.split()] for l in r.splitlines()]); assert v.shape == (n, 120+3+78), v.shape; q = v[:, :120].reshape(n, 3, 20, 2).transpose(1, 2, 0, 3); g = dict(b0=v[:, 121], b1=v[:, 122]); g['b0'] = np.where(v[:, 120] > 0, 0, g['b0']); p = 123
    for nm, sh in (('r1', (3,)), ('r2', (3, 3)), ('r3', (3, 3, 3)), ('s1', (3,)), ('s2', (3, 3)), ('s3', (3, 3, 3))): c = int(np.prod(sh)); g[nm] = np.where(v[:, 120] > 0, np.inf, np.moveaxis(v[:, p:p+c].reshape((n,)+sh), 0, -1)); p += c
    return q[..., 0], q[..., 1], g
ex = direct(np.array([[.05, 0, 0, 0], [-75, -30, -.3, 20], [1.55, 1.6, 1.6, 1.6]])); print('direct B_z in tesla at (.05,-75,1.55), (0,-30,1.6), (0,-.3,1.6), (0,20,1.6) mm: %s' % ' '.join('%.6e' % v for v in ex[2, 0]))
p1, p2 = points(size1), points(size2); B1 = [direct(q) for q in p1]; B2 = [direct(q) for q in p2]; b1 = judge('program 1', B1, [shapes(q) for q in B1], program1()); b2 = judge('program 2', B2, [shapes(q) for q in B2], program2('field')); b3 = judge('CONTROL program 2, old sign', B2, [shapes(q) for q in B2], program2('fieldold'))
print('RESULT field check: %s; control (sign exchanged for y < 0) %s; RSS %.0f MB' % ('PASSED' if b1 == b2 == 0 else 'FAILED', 'fails, as it must' if b3 > 0 else 'PASSED BUT MUST FAIL', rss(290))); sys.exit(0 if b1 == b2 == 0 and b3 > 0 else 1)
