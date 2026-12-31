#!/usr/bin/env python3
"""Check of the Prandtl ceiling by direct quadrature (written from zero, no harmonics are used).
One collision: c=(G+r)/sqrt2, c1=(G-r)/sqrt2, r turns by the angle chi into r'.  A cross section is a table of
non-negative numbers B[j,l] = g sigma at the nodes r_j (relative speed) and y_l = cos chi.  Because every other integral
(G, direction of r, azimuth) is done by Gauss rules that are exact for the polynomials used, every table is an
exact admissible collision law (a sum of point masses), so the inequality must hold to rounding.
R = lambda/(kappa^2 floor); the theorem says R >= 1, Pr = (1-1/d)/R.  Floating point, one thread, about 100 MB."""
import sys, resource, numpy as np
from fractions import Fraction as Q
from scipy.special import eval_genlaguerre as lag, roots_genlaguerre, roots_jacobi
fails = 0
def ok(name, cond, note=''):
    global fails
    fails += (not cond); print(('ok ' if cond else 'BROKEN ') + name + '  ' + note, flush=True)
def peak(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**(20 if sys.platform == 'darwin' else 10)

class Gas:
    """kernels K[j,l,(block),p,q] for d dimensions, N terms, B ~ r^m times a table; extra = further values of cos chi"""
    def __init__(s, d, N, m=0.0, nr=14, ny=9, extra=()):
        s.d, s.N = d, N; al = d/2-1
        g2, wg = roots_genlaguerre(N+3, al); r2, wr = roots_genlaguerre(nr, al+m/2)
        wg = wg/wg.sum(); wr = wr/roots_genlaguerre(nr, al)[1].sum()
        x, wx = roots_jacobi(2*N+4, (d-3)/2, (d-3)/2); wx = wx/wx.sum()
        y, wy = roots_jacobi(ny, (d-3)/2, (d-3)/2); wy = wy/wy.sum()
        s.y, s.wy, s.r2 = np.append(y, extra), np.append(wy, np.zeros(len(extra))), r2
        if d == 2: u, wu = np.array([1., -1.]), np.array([.5, .5])
        else: u, wu = roots_jacobi(2*N+4, (d-4)/2, (d-4)/2); wu = wu/wu.sum()
        G, X, U = [a.ravel() for a in np.meshgrid(np.sqrt(g2), x, u, indexing='ij')]
        W = (wg[:, None, None]*wx[None, :, None]*wu[None, None, :]).ravel(); st = np.sqrt(1-X*X)
        n = N+1; s.V = np.zeros((nr, len(s.y), 2, 2, n, n)); s.S = np.zeros((nr, len(s.y), 2, 2, N, N))
        for j in range(nr):
            r = np.sqrt(r2[j]); R0 = np.array([r*st, 0*X, r*X]); Gv = np.array([0*G, 0*G, G])
            for l, yy in enumerate(s.y):
                sc = np.sqrt(max(0., 1-yy*yy)); e1 = np.array([X, 0*X, -st]); e2 = np.array([0*X, 1+0*X, 0*X])
                R1 = yy*R0 + r*sc*(U*e1 + np.sqrt(1-U*U)*e2)
                P = [(Gv+R0)/2**.5, (Gv+R1)/2**.5, (Gv-R0)/2**.5, (Gv-R1)/2**.5]; sg = [1, -1, 1, -1]
                sq = [(p*p).sum(0) for p in P]
                a = [np.array([lag(p, d/2, q) for p in range(n)]) for q in sq]
                b = [np.array([lag(p, d/2+1, q) for p in range(N)]) for q in sq]
                for A in range(4):
                    for C in range(4):
                        dot = (P[A]*P[C]).sum(0); w = W*wr[j]*sg[A]*sg[C]
                        s.V[j, l, A//2, C//2] += (a[A]*(w*dot)) @ a[C].T
                        s.S[j, l, A//2, C//2] += (b[A]*(w*(dot**2-sq[A]*sq[C]/d))) @ b[C].T
        z, wz = roots_genlaguerre(2*N+4, al); wz = wz/wz.sum()          # linear terms <J.V_p>, <T:S_p>
        s.lj = np.array([(wz*z*(z-(d+2)/2)*lag(p, d/2, z)).sum() for p in range(n)])
        s.lt = np.array([(wz*z*z*(1-1/d)*lag(p, d/2+1, z)).sum() for p in range(N)])
        s.k2 = (d/(d-1))**2
    def one(s, B, full=False):                                          # one species
        DV = np.einsum('jl,jlabpq->pq', B, s.V)[1:, 1:]/4; DS = np.einsum('jl,jlabpq->pq', B, s.S)/4
        if np.linalg.eigvalsh(DV)[0] <= 0 or np.linalg.eigvalsh(DS)[0] <= 0: return np.nan
        L = s.lj[1:] @ np.linalg.solve(DV, s.lj[1:]); H = s.lt @ np.linalg.solve(DS, s.lt)
        return (L, H) if full else L/(s.k2*H)
    def two(s, x1, B11, B22, B12):                                      # two species of equal mass, zero diffusion flux
        x = (x1, 1-x1); out = []
        for K, lin, c in ((s.V, s.lj, 1), (s.S, s.lt, 0)):
            n = len(lin); D = np.zeros((2*n, 2*n)); M = np.einsum('jl,jlabpq->abpq', B12, K)*x[0]*x[1]/2
            for a in range(2):
                D[a*n:(a+1)*n, a*n:(a+1)*n] += np.einsum('jl,jlabpq->pq', (B11, B22)[a], K)*x[a]**2/4
                for b in range(2): D[a*n:(a+1)*n, b*n:(b+1)*n] += M[a, b]
            keep = [i for i in range(2*n) if i % n >= c]; v = np.concatenate([x[0]*lin, x[1]*lin])[keep]
            out.append(v @ np.linalg.solve(D[np.ix_(keep, keep)], v))
        return out[0]/(s.k2*out[1])

rng = np.random.default_rng(20270101)
def table(g):
    B = np.exp(rng.normal(0, rng.uniform(0, 4), (len(g.r2), len(g.y)))); B *= rng.random(B.shape) < rng.uniform(.15, 1)
    return B*np.exp(rng.uniform(-1.5, 1.5)*np.log(g.r2))[:, None] + 1e-9*g.wy
# 1. known gases
hs = [Gas(3, N, m=1).one(np.outer(np.ones(14), Gas(3, 1).wy)) for N in (1, 2, 4, 6)]
ok('hard spheres', 0 < 2/3/hs[3]-.660694 < 5e-6 and hs[1] < hs[2] < hs[3] and abs(hs[0]-1) < 1e-12, 'Pr for 1, 2, 4, 6 terms: ' + ' '.join('%.6f' % (2/3/h) for h in hs) + ' (published .660694)')
# 2. random collision laws
for d, num in ((3, 1000), (2, 1000), (4, 500), (7, 500)):
    g = Gas(d, 4); R = np.array([g.one(table(g)) for _ in range(num)])
    ok('random laws d=%d' % d, np.isfinite(R).all() and R.min() > 1-1e-9, '%d laws, R from %.7f to %.3f, Pr at most %.7f of 1-1/d=%.4f' % (num, R.min(), R.max(), (1-1/d)/R.min(), 1-1/d))
    if d == 3:
        g3 = g; ok('(must fail) floor raised by 2 per cent', (R < 1.02).any(), '%d laws below' % (R < 1.02).sum())
# 3. equality: viscosity part of g sigma constant, angle law random for every g
for d in (2, 3, 5):
    g = Gas(d, 4); B = rng.random((14, 9))**4; B /= (B*(1-g.y**2)).sum(1)[:, None]; e = g.one(B)
    ok('equality d=%d' % d, abs(e-1) < 1e-10, 'viscosity cross section ~ 1/g, angle law changes with g: R-1 = %.1e' % (e-1))
B = rng.random((14, 9))**4; B /= (B*(1-g3.y)).sum(1)[:, None]; e = g3.one(B)
ok('(must fail) equality with the momentum-transfer section ~ 1/g instead', e > 1+1e-5, 'R = %.6f' % e)
# 4. controls: relaxation model, cross sections with a negative part
L, H = g3.lj[1]**2/(15/4), g3.lt[0]**2/(5/2)
ok('(must fail) BGK relaxation', abs(L/(9/4*H)-2/3) < 1e-12, 'R = %.6f, Pr = %.6f: not a sum over collisions' % (L/(9/4*H), 2/3*9/4*H/L))
def bath(g, B):                                                         # test atoms in a bath of the same mass: odd harmonics stay in
    DV = np.einsum('jl,jlpq->pq', B, g.V[:, :, 0, 0])[1:, 1:]; DS = np.einsum('jl,jlpq->pq', B, g.S[:, :, 0, 0])
    return (g.lj[1:] @ np.linalg.solve(DV, g.lj[1:]))/(g.k2*(g.lt @ np.linalg.solve(DS, g.lt)))
q = np.array([bath(g3, table(g3)) for _ in range(300)])
ok('(must fail) test atoms in a bath, partner left out', q.min() < .9, '%d of 300 laws below 1, lowest R = %.4f' % ((q < 1).sum(), q.min()))
m = .02; q = Gas(3, 2, m=m).one(np.outer(np.ones(14), g3.wy))-1; w = (2/21-3/49)*(m/2)**2
ok('Kihara second approximation near Maxwell molecules', abs(q/w-1) < .02, 'R-1 = %.4e, (2/21-3/49) x^2 = %.4e' % (q, w))
# 5. mixture of two species of equal mass; exact numbers in rational arithmetic
def solve(h, a1, a2):   # (1/2)(h a_s u_s + u_s - u_t) = 1, returns mean of u
    p, q = h*a1+1, h*a2+1; det = p*q-1; return ((2*q+2)/det + (2*p+2)/det)/2
lam, eta = Q(15, 4)*solve(Q(2, 3), Q(1), Q(100)), Q(5, 2)*solve(Q(1), Q(1), Q(100)); Rx = lam/(Q(9, 4)*eta); Px = Q(2, 3)/Rx
gm = Gas(3, 4, extra=(-1., np.cos(np.radians(174)))); iso = np.outer(np.ones(14), gm.wy); D, Hh = gm.one(iso, True)
iso = iso*(Hh/(5/2))            # now L T = T for one species
ex = np.zeros_like(iso); ex[:, -2] = 1.; near = np.zeros_like(iso); near[:, -1] = 1.
r1, r2 = gm.two(.5, iso, 100*iso, ex), gm.two(.5, iso, 100*iso, near)
ok('(must fail) mixture, exchange scattering', Px == Q(17605, 21507) and abs(r1-float(Rx)) < 1e-9, 'exact Pr = %s = %.6f, quadrature %.6f; with 174 instead of 180 degrees %.6f' % (Px, float(Px), 2/3/r1, 2/3/r2))
ok('mixture of two equal species is one species', abs(gm.two(.3, iso, iso, iso)-1) < 1e-9 and abs(gm.two(.5, 0*iso, 0*iso, iso)-1) < 1e-9)
# 6. two spin states, only unlike spins collide, isotropic
for name, m in (('constant cross section', 1), ('cross section ~ 1/g^2 (unitarity)', -1)):
    row = []
    for x1 in (.5, .7, .9, .97):
        v = []
        for N in (3, 6):
            q = Gas(3, N, m=m); I = np.outer(np.ones(14), q.wy); v.append(2/3/q.two(x1, 0*I, 0*I, I))
        row.append('%.2f: %.4f %.4f' % (x1, *v))
    ok('spin mixture, ' + name, float(row[0][6:12]) < 2/3 < float(row[2][6:12]), 'Pr for majority share, orders 3 and 6: ' + '; '.join(row))
print('figure: B ~ g^m, isotropic, order 6, Pr:', ' '.join('%g:%.5f' % (m, 2/3/Gas(3, 6, m=m).one(np.outer(np.ones(14), g3.wy))) for m in (-2, -1.5, -1, -.5, 0, .5, 1, 1.5, 2, 2.5, 3)))
print('peak MB %.0f' % peak()); print('RESULT ALL PASSED' if not fails else 'RESULT FAILED %d' % fails); sys.exit(fails > 0)
