"""Constants of the paper in floating point.
 1. The dipole matrix D^(k) by an Ewald sum: smallest eigenvalue on a grid, and the bound of Lemma 2.1 (elementary sums).
 2. c_1(omega), s_inf, and c_2(omega) of Section 7 by sums on a shifted momentum grid, extrapolated in 1/n; comparison with the
    second- and fourth-order constants of the Froehlich polaron for omega -> 0.
 usage: constants.py [n1 n2]     (grid sizes for c_2, even; default 48 72)"""
import sys, math
import numpy as np
from scipy.special import erfc
from scipy.fft import rfftn, irfftn

PI = math.pi
ALPHA = 1.8                                                     # Ewald parameter; the result does not depend on it
g = np.arange(-3, 4)
LAT = np.stack(np.meshgrid(g, g, g, indexing='ij'), -1).reshape(-1, 3).astype(float)
LAT = LAT[(LAT**2).sum(1) > 0]
_r = np.linalg.norm(LAT, axis=1)
_c = 2*ALPHA/math.sqrt(PI)*np.exp(-(ALPHA*_r)**2)
_B = erfc(ALPHA*_r)/_r**3 + _c/_r**2                            # short range part of D:  B 1 - C r r^T
_C = (3*_B + 2*ALPHA**2*_c)/_r**2
DS = _B[:, None, None]*np.eye(3) - _C[:, None, None]*LAT[:, :, None]*LAT[:, None, :]
GS = _B[:, None]*LAT                                            # short range part of G = r/|r|^3
REC = 2*PI*np.stack(np.meshgrid(g, g, g, indexing='ij'), -1).reshape(-1, 3)


def symbols(k):
    """D^(k) and Im G^(k) (G^ is imaginary) for an array of momenta (m,3)."""
    k = np.atleast_2d(k)
    ph = k@LAT.T
    D = np.einsum('mr,rij->mij', np.cos(ph), DS)
    G = -np.einsum('mr,ri->mi', np.sin(ph), GS)
    q = k[:, None, :] + REC[None]
    q2 = (q**2).sum(-1)
    w = 4*PI*np.exp(-q2/4/ALPHA**2)/q2
    D += np.einsum('mK,mKi,mKj->mij', w, q, q) - np.eye(3)*4*ALPHA**3/3/math.sqrt(PI)
    return D, G - np.einsum('mK,mKi->mi', w, q)


def chi_of(eps):
    return 3*(eps - 1)/(eps + 2)/(4*PI)


def modes(k, chi):
    """eigenvalues O_i of Om = (1 + chi D^)^(1/2) and the squares of the components of G^."""
    O = np.empty((len(k), 3)); G2 = np.empty((len(k), 3))
    for s in range(0, len(k), 400):
        D, G = symbols(k[s:s+400])
        w, U = np.linalg.eigh(np.eye(3) + chi*D)
        O[s:s+400] = np.sqrt(w)
        G2[s:s+400] = np.einsum('mji,mj->mi', U, G)**2
    return O, G2


def graded(n):
    s, w = np.polynomial.legendre.leggauss(n)
    s = (s + 1)/2; w = w/2
    k = PI*s**3; w = 3*s**2*w
    return np.stack(np.meshgrid(k, k, k, indexing='ij'), -1).reshape(-1, 3), np.einsum('i,j,k->ijk', w, w, w).ravel()


def one_particle(chi, om, t, n=28):
    """c_1 of one particle with hopping t, and s_inf."""
    k, W = graded(n)
    O, G2 = modes(k, chi)
    e = (2 - 2*np.cos(k)).sum(1)[:, None]
    return float((W[:, None]*chi/2*G2*om/(O*(om*O + t*e))).sum()), float((W[:, None]*chi/2*G2/O**2).sum())


def lemma21(a):
    """right-hand side of Lemma 2.1 for the Ewald parameter a."""
    shells = {}
    for r in np.ndindex(9, 9, 9):
        m = sum((x - 4)**2 for x in r)
        if 0 < m <= 16: shells[m] = shells.get(m, 0) + 1
    tot = 4*a**3/(3*math.sqrt(PI))
    for m, N in shells.items():
        c = 2*a/math.sqrt(PI)*math.exp(-a*a*m)
        b = math.erfc(a*math.sqrt(m))/m**1.5 + c/m
        d = 3*b + 2*a*a*c                                       # = C r^2
        tot += 2*(d - b) + 4*b if m == 1 else N*(b + d/3)
    return tot


def c2_sum(eps, t, oms, n):
    """c_2 of one particle on the grid 2 pi (i + 1/2)/n; Section 7 with 1/x = int e^(-s x) ds and convolutions by FFT."""
    chi = chi_of(eps); h = n//2
    q = 2*PI*(np.arange(h) + .5)/n
    k = np.stack(np.meshgrid(q, q, q, indexing='ij'), -1).reshape(-1, 3)
    O, G2 = modes(k, chi)
    e = (2 - 2*np.cos(k)).sum(1)[:, None]
    fold = np.minimum(np.arange(n), n - 1 - np.arange(n)); ix = np.ix_(fold, fold, fold)
    p = 2*PI*(np.arange(n) + 1)/n
    ep = (2 - 2*np.cos(np.stack(np.meshgrid(p, p, p, indexing='ij'), -1))).sum(-1)
    out = []
    for om in oms:
        w = om*chi/2*G2/O; d = 1/(om*O + t*e)
        c1 = float((w*d).mean(0).sum()); n2 = float((w*d*d).mean(0).sum())
        u = np.linspace(math.log(1e-4), math.log(14/om), 56); X = 0.
        for j, uu in enumerate(u):
            s = math.exp(uu); x = np.exp(-s*om*O)
            A, B, C = (rfftn((f*x).sum(1).reshape(h, h, h)[ix]) for f in (w, w*d*d, w*d))
            conv = irfftn(A*B + C*C, s=(n, n, n))
            F = float((conv*np.exp(-s*t*ep)).sum())/n**6
            if j == 0: X += 1e-4*F
            X += s*F*(u[1] - u[0])*(.5 if j in (0, len(u) - 1) else 1.)
        out.append((c1, n2, c1*n2 - X))
    return np.array(out)


if __name__ == '__main__':
    ok = True
    x = np.linspace(0, PI, 31); lo = 9.
    for i in x:
        k = np.stack(np.meshgrid([i], x, x, indexing='ij'), -1).reshape(-1, 3) + 1e-7
        lo = min(lo, float(np.linalg.eigvalsh(symbols(k)[0]).min()))
    y = -4*PI/3/lo
    print('smallest eigenvalue of D^ on a 31^3 grid: %.6f (at k = (pi,pi,0): %.6f); chi_c = %.6f, eps limit %.4f'
          % (lo, np.linalg.eigvalsh(symbols(np.array([[PI, PI, 1e-7]]))[0])[0][0], -1/lo, (1 + 2*y)/(1 - y)))
    b = lemma21(1.68); y = 4*PI/3/b
    print('Lemma 2.1 with a = 1.68: D^ >= -%.4f; chi < %.5f; eps < %.4f' % (b, 1/b, (1 + 2*y)/(1 - y)))
    ok &= abs(lo + 5.35358) < 1e-3 and b < 6.13 and (1 + 2*y)/(1 - y) > 7.4
    eps, t = 6., 1.; chi = chi_of(eps)
    print('eps = 6, t = 1: s_inf = %.5f' % one_particle(chi, 1., t)[1])
    n1, n2 = (int(a) for a in sys.argv[1:3]) if len(sys.argv) > 2 else (48, 72)
    oms = [2., .5, .1, .03]
    a, b = c2_sum(eps, t, oms, n1), c2_sum(eps, t, oms, n2)
    ex = (n2*b - n1*a)/(n2 - n1)
    OLO = math.sqrt(4*PI*chi*eps/(eps - 1)); lim1 = (1 - 1/eps)/2*math.sqrt(OLO/t); lim2 = -0.01591962*(1 - 1/eps)**2/(4*t)
    print('one particle, eps = 6, t = 1, grids %d and %d, extrapolated in 1/n' % (n1, n2))
    print('  omega    c_1 (graded)  c_1 (grid)   c_1/omega^.5   |eta|^2 omega^.5   c_2 (n1)    c_2 (n2)    c_2 (extrapolated)')
    for i, om in enumerate(oms):
        c = one_particle(chi, om, t)[0]
        print('  %-7g  %.5f       %.5f      %.4f         %.4f             %.6f   %.6f   %.6f' % (om, c, ex[i, 0], c/om**.5, ex[i, 1]*om**.5, a[i, 2], b[i, 2], ex[i, 2]))
        ok &= abs(c - ex[i, 0]) < 4e-3
    print('  Froehlich polaron, omega -> 0: c_1/omega^.5 -> %.4f, c_2 -> %.6f' % (lim1, lim2))
    ok &= abs(ex[-1, 2]/lim2 - 1) < .05                           # c_2 at omega = 0.03 against the Froehlich polaron
    print('RESULT PASSED' if ok else 'RESULT FAILED')
