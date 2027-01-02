"""Ewald's kernel V^ = V + alpha on cubes, by Fourier transform: why the charge of a block must be held, and the constants that must not depend on L."""
import numpy as np
from math import pi, sqrt
from scipy.special import erfc
from common import check, must_fail, end, memory
def kernel(L):
    """v(p)+alpha on the grid p = 2 pi k/L; p = 0 set to 0"""
    p = 2*pi*np.arange(L//2+1)/L; n = len(p); a = sqrt(pi); R = range(-4, 5); c = {i: np.cos(p*i) for i in R}; s = np.full((n, n, n), -2*a/sqrt(pi))
    X, Y, Z = p[:, None, None], p[None, :, None], p[None, None, :]
    for i in R:
        for j in R:
            for k in R:
                q = i*i+j*j+k*k
                if 0 < q <= 20: s += erfc(a*sqrt(q))/sqrt(q)*c[i][:, None, None]*c[j][None, :, None]*c[k][None, None, :]
    for i in range(-2, 3):
        for j in range(-2, 3):
            for k in range(-2, 3):
                q = (X+2*pi*i)**2+(Y+2*pi*j)**2+(Z+2*pi*k)**2; q[q < 1e-12] = np.inf; s += 4*pi/q*np.exp(-q/(4*a*a))
    s -= s[-1, -1, -1]; s[0, 0, 0] = 0; f = np.minimum(np.arange(L), L-np.arange(L)); return s[np.ix_(f, f, f)]
ap = lambda K, x: np.fft.ifftn(K*np.fft.fftn(x)).real
def means(x, k):
    L = x.shape[0]; y = x.reshape(L//k, k, L//k, k, L//k, k).mean((1, 3, 5)); return y.repeat(k, 0).repeat(k, 1).repeat(k, 2)
k = 4; rows = []; rng = np.random.default_rng(3)
for L in (8, 16, 32, 64):
    K = kernel(L); x = np.arange(L)-L/2+.5; p = 2*pi*np.arange(L)/L; E = 2-2*np.cos(p); E = E[:, None, None]+E[None, :, None]+E[None, None, :]
    DL = np.sum(K*K*E)/L**3
    gam = 1/(1+(x[:, None]**2+x[None, :]**2)/4); gam = np.repeat(gam[:, :, None], L, 2); gam = means(gam, k); gam[gam < 1/(1+3.)] = 0     # a tube around a line, constant on blocks
    loose = -gam*.5; e1 = np.sum(loose*ap(K, loose))/2/L                           # mean charge 1/2 per site, lowered by the factor 1-gam
    s = np.sign(rng.normal(size=(L,)*3))*.5; s0 = s-means(s, k); bound = -gam*s0; e2 = np.sum(bound*ap(K, bound))/2/L     # the same strength, block charge fixed
    u = rng.normal(size=(L,)*3); o = []
    for _ in range(40): u = ap(K, u-means(u, k)); u -= means(u, k); o.append(np.linalg.norm(u)); u /= o[-1]
    Ki = np.zeros_like(K); Ki[K > 1e-9] = 1/K[K > 1e-9]; one = {}
    for q in (2, 4, 8):
        if q < L: b = np.zeros((L,)*3); b[:q, :q, :q] = 1; eB = ap(Ki, b); one[q] = np.sum(b*eB)/q**2
    u = rng.normal(size=(L,)*3); u = means(u, k); t = []
    for _ in range(40): u = means(ap(Ki, u), k); t.append(np.linalg.norm(u)); u /= t[-1]
    rows.append((L, DL, e1, e2, o[-1], t[-1], one)); memory()
    print('   L = %d: D_L %.3f; energy per length of the line: block charge free %.3f, fixed %.3f; norm of P V^ P %.3f; norm between blocks %.3f; <1,V^-1 1>/k^2 %s' % (L, DL, e1, e2, o[-1], t[-1], {a: round(float(b), 3) for a, b in one.items()}))
g = [b[2]-a[2] for a, b in zip(rows, rows[1:])]; f = [b[3] for b in rows]
must_fail('block charge free: energy per length bounded', min(g[1:]) > .8*g[1] > 0, 'each doubling of L adds %.3f, %.3f, %.3f: a logarithm' % tuple(g))
check('block charge fixed: energy per length bounded', max(f) < 2*min(f) and abs(f[-1]-f[-2]) < .35*f[-2], ' '.join('%.3f' % x for x in f))
check('the constants do not grow with L', abs(rows[-1][4]-rows[-2][4]) < .05*rows[-2][4] and abs(rows[-1][5]-rows[-2][5]) < .05*rows[-2][5])
check('<1_B, V^-1 1_B> is at most a constant times k^2', max(v for r in rows for v in r[6].values()) < 1.1)
check('D_L approaches D = 15.2 from below', rows[0][1] < rows[1][1] < rows[2][1] < rows[3][1] < 15.21 and abs(2*rows[3][1]-rows[2][1]-15.196) < .05, '%.3f' % (2*rows[3][1]-rows[2][1]))
# charges fall off like 1/distance^4: e_B = V^-1 1_B for an even block, and not for an odd one
L = 64; K = kernel(L); Ki = np.zeros_like(K); Ki[K > 1e-9] = 1/K[K > 1e-9]; res = {}
for q in (4, 3):
    b = np.zeros((L,)*3); b[:q, :q, :q] = 1; eB = np.abs(ap(Ki, b)); res[q] = [max(eB[q-1+r, 1, 1], eB[q+r, 1, 1]) for r in (4, 8, 16)]
check('even block: the charge e_B decays like the fourth power', res[4][0]/res[4][1] > 7 and res[4][1]/res[4][2] > 7, ' '.join('%.1e' % x for x in res[4]))
must_fail('odd block: the same decay', res[3][0]/res[3][1] < 4, ' '.join('%.1e' % x for x in res[3]))
end()
