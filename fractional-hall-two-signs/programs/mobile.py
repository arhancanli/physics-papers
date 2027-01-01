#!/usr/bin/env python3
"""Mobile electrons on small tori, FLOATING POINT check (no proof uses it).
Written from the formulas in the statement file of K. Misaki: P = C G C / F, h = (6 - (cos kx + cos ky)/2)(1 - P),
K = sum h_xy c*_x c_y + sum n_x0 n_x1 - mu (n - N), LH = 3N, twist (sx, sy).  One spin sees h, the other its conjugate.
States of energy 0 lie in the flat band of h and are killed by every c_x0 c_x1; they are counted one total momentum at a time.
Run: python mobile.py           (about a minute; last line OK or BAD)
     python mobile.py L H       count for one torus"""
import sys, resource, itertools, numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import eigsh, LinearOperator
bad = []; TP = 2*np.pi
def check(name, ok, text=''):
    print('%-70s %s %s' % (name, 'ok' if ok else 'BAD', text), flush=True)
    if not ok: bad.append(name)
def peak():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1 << 20)
    if sys.platform != 'darwin': m *= 1024
    if m > 280: print('STOP memory', m); sys.exit(3)
    return m
g = TP/np.sqrt(3); p1 = 1/g; S = 9
n1, n2 = [v.ravel() for v in np.meshgrid(np.arange(-S, S+1), np.arange(-S, S+1))]
zn = np.sqrt(g)*(n1 + np.exp(1j*np.pi/3)*n2); sgn = 1 - 2*((n1*n2) % 2); gau = np.exp(-abs(zn)**2/2)
def proj(kx, ky):
    """rows: value and first derivative at w = 0; columns j = 0, 1: f_j = sum sgn e^{-i n.k} e^{conj(z) w - |z|^2/2} (w - z)^j"""
    f = sgn*np.exp(-1j*(n1*kx + n2*ky))*gau
    G = np.array([[f.sum(), (f*(-zn)).sum()], [(f*zn.conj()).sum(), (f*(zn.conj()*(-zn) + 1)).sum()]])
    C = np.diag([np.sqrt(1-p1), np.sqrt(p1)]); A = C@G@C
    return A/np.trace(A)
def h(kx, ky): return (6 - (np.cos(kx) + np.cos(ky))/2)*(np.eye(2) - proj(kx, ky))
def conj_proj(kx, ky): return proj(-kx, -ky).conj()       # complex conjugate hopping amplitudes in real space
def torus(L, H, sx, sy, f=h):
    """hopping matrix, orbital (x, y, a) -> 2 (x + L y) + a; twist as a phase on the hoppings across two seams"""
    A = np.zeros((L*H, 2, L*H, 2), complex); X = np.array([(x, y) for y in range(H) for x in range(L)])
    for a in range(L):
        for b in range(H):
            k = np.array([(TP*a + sx)/L, (TP*b + sy)/H]); u = np.exp(-1j*(X@k)); A += np.einsum('x,y,ab->xayb', u, u.conj(), f(*k))/(L*H)
    return A.reshape(2*L*H, 2*L*H)
memo = {}
def orbital(P, kx, ky):
    """vector of the flat band at k, the same array whenever k is the same mod 2 pi"""
    key = (P.__name__, round(kx/TP*1e6) % 1000000, round(ky/TP*1e6) % 1000000)
    if key not in memo:
        e, v = np.linalg.eigh(P(kx, ky)); assert abs(e[1]-1) < 1e-9 and abs(e[0]) < 1e-9; memo[key] = v[:, 1]
    return memo[key]
class Torus:
    def __init__(s, L, H, N=None):
        s.L, s.H, s.M = L, H, L*H; s.N = N or L*H//3; M = s.M
        s.ks = [(a, b) for b in range(H) for a in range(L)]; s.num = {k: i for i, k in enumerate(s.ks)}
        gen = lambda n: np.sort(np.fromiter((sum(1 << i for i in c) for c in itertools.combinations(range(M), n)), dtype=np.int64))
        b = gen(s.N); s.small = gen(s.N-2)
        kx = sum(((b >> i) & 1)*s.ks[i][0] for i in range(M)) % L; ky = sum(((b >> i) & 1)*s.ks[i][1] for i in range(M)) % H
        s.sec = {(X, Y): b[(kx == X) & (ky == Y)] for X in range(L) for Y in range(H)}
    def u(s, sx, sy, P): return np.array([orbital(P, (TP*a+sx)/s.L, (TP*b+sy)/s.H) for a, b in s.ks])
    def lowest(s, K, sx=0., sy=0., P=proj, k=12, values=False):
        """eigenvalues and vectors of sum_x (c_x0 c_x1)* (c_x0 c_x1) on the flat band, total momentum K"""
        c = s.sec[K]; d = len(c); u = s.u(sx, sy, P).conj() ; R, C, V = [], [], []; q = [np.zeros(0)]
        for i in range(s.M):
            for j in range(i+1, s.M):
                w = np.nonzero(((c >> i) & 1) & ((c >> j) & 1))[0]
                if len(w) == 0: continue
                t = c[w]; z = (t >> (i+1)) & ((1 << (j-i-1)) - 1); par = np.zeros(len(t), int)
                for b in range(j-i-1): par ^= (z >> b) & 1
                Q = s.num[((s.ks[i][0]+s.ks[j][0]) % s.L, (s.ks[i][1]+s.ks[j][1]) % s.H)]; v = u[i, 0]*u[j, 1]-u[j, 0]*u[i, 1]
                R.append(Q*len(s.small) + np.searchsorted(s.small, t ^ (1 << i) ^ (1 << j))); C.append(w.astype(np.int32)); V.append(v.conj()*(1-2*par))
        R, C, V = map(np.concatenate, (R, C, V)); R = np.unique(R, return_inverse=True)[1].astype(np.int32)
        B = sp.csr_matrix((V, (R, C)), shape=(R.max()+1, d))/np.sqrt(s.M); BH = B.conj().T.tocsr()
        if d <= 600:
            A = (BH@B).toarray(); return (np.linalg.eigvalsh(A), None) if values else np.linalg.eigh(A)
        e, v = eigsh(LinearOperator((d, d), matvec=lambda x: BH@(B@x), dtype=complex), k=k, which='SA', ncv=50, tol=1e-9); o = np.argsort(e); return e[o], v[:, o]
    def count(s, *a, **kw):
        per, nxt = {}, 9e9
        for K in s.sec:
            e = s.lowest(K, *a, values=True, **kw)[0]; z = int((abs(e) < 1e-8).sum()); r = e[e >= 1e-8]; nxt = min(nxt, r[0] if len(r) else 9e9); peak()
            if z: per[K] = z
        return sum(per.values()), nxt, per
    def chern(s, secs, P, grid):
        """Chern number of the zero states in the sectors secs over the torus of twists; orbitals carry momentum (2 pi a + sx)/L, and
        a twist larger by 2 pi is the same problem with the momentum labels moved by one"""
        t = [TP*i/grid for i in range(grid+1)]; occ = {K: ((s.sec[K][:, None] >> np.arange(s.M)) & 1).astype(bool) for K in s.sec}
        W = {}
        for i in range(grid):
            for j in range(grid):
                vs = []
                for K in secs:
                    e, v = s.lowest(K, t[i], t[j], P); assert abs(e[0]) < 1e-8 < e[1]; vs.append((K, v[:, 0]))
                W[i, j] = vs
        def moved(vs, dx, dy):
            out = []
            for K, v in vs:                     # label (a, b) at twist 0 becomes (a - dx, b - dy) at twist 2 pi
                new = np.array([s.num[((a-dx) % s.L, (b-dy) % s.H)] for a, b in s.ks]); c = s.sec[K]; o = occ[K]
                K2 = ((K[0]-s.N*dx) % s.L, (K[1]-s.N*dy) % s.H); x = np.zeros(len(s.sec[K2]), complex)
                for r in range(len(c)):
                    p = new[np.nonzero(o[r])[0]]; inv = sum(int(p[i] > p[j]) for i in range(len(p)) for j in range(i+1, len(p)))
                    x[np.searchsorted(s.sec[K2], sum(1 << int(i) for i in p))] = v[r]*(-1)**inv
                out.append((K2, x))
            return out
        for i in range(grid): W[i, grid] = moved(W[i, 0], 0, 1)
        for j in range(grid+1): W[grid, j] = moved(W[0, j], 1, 0)
        def link(p, q):
            f = (s.u(t[p[0]], t[p[1]], P).conj()*s.u(t[q[0]], t[q[1]], P)).sum(1); m = np.zeros((len(secs), len(secs)), complex)
            for a, (K, v) in enumerate(W[p]):
                for b, (K2, w) in enumerate(W[q]):
                    if K == K2: m[a, b] = (v.conj()*w*np.where(occ[K], f, 1).prod(1)).sum()
            return np.linalg.det(m)
        return sum(np.angle(link((i, j), (i+1, j))*link((i+1, j), (i+1, j+1))*link((i+1, j+1), (i, j+1))*link((i, j+1), (i, j))) for i in range(grid) for j in range(grid))/TP
if __name__ == '__main__':
    if len(sys.argv) > 2:
        L, H = map(int, sys.argv[1:3]); z, nx, per = Torus(L, H).count(k=8); print('%d x %d: zero states %d, next %.6f, %s, peak %.0f MB' % (L, H, z, nx, per, peak())); sys.exit()
    rng = np.random.default_rng(3); ks = rng.uniform(0, TP, (200, 2))
    e1 = max(np.abs(proj(*k)@proj(*k) - proj(*k)).max() for k in ks); e2 = max(np.abs(proj(*k) - proj(*k).conj().T).max() for k in ks)
    check('P(k) is a projection of rank one at 200 random k', max(e1, e2) < 1e-10, '(error %.1e)' % max(e1, e2))
    K = 48; T = np.array([[h(TP*a/K, TP*b/K) for b in range(K)] for a in range(K)]); hop = np.fft.fft2(T, axes=(0, 1))/K**2
    print('  largest hopping amplitude at distance 0..6 along x:', ' '.join('%.1e' % np.abs(hop[r, 0]).max() for r in range(7)), '; largest imaginary part %.3f' % np.abs(hop.imag).max())
    up = lambda a, b: torus(3, 5, a, b); dn = lambda a, b: torus(3, 5, -a, -b).conj()
    check('a twist by 2 pi gives the same matrix', np.allclose(up(0.7, 1.9), up(0.7 + TP, 1.9)))
    check('conjugate amplitudes = conjugate projection, the same twist', np.allclose(dn(0.7, 1.9), torus(3, 5, 0.7, 1.9, lambda a, b: h(-a, -b).conj())) and not np.allclose(dn(0.7, 1.9), up(0.7, 1.9)))
    print('states of energy 0 with LH/3 electrons (the hypothesis says 3 on all LARGE tori)')
    for L, H, want in ((3, 3, 21), (3, 4, 28), (3, 5, 3), (3, 6, 3), (3, 7, 3)):
        z, nx, per = Torus(L, H).count(); print('  %d x %d: %2d, next level %.6f%s' % (L, H, z, nx, '' if z == 3 else '   <- torus too small')); 
        if z != want: bad.append('count')
    X = Torus(3, 5)
    for name, P in (('h', proj), ('conjugate h', conj_proj)):
        z, nx, per = X.count(0.7, 1.9, P=P); check('3 x 5, twist (0.7, 1.9), %s: 3 states of energy 0' % name, z == 3, 'next %.6f' % nx)
        c = X.chern(list(per), P, 8); check('   Chern number of the three states', abs(c - (1 if P is proj else -1)) < 1e-6, '%.6f' % c)
    print('controls'); peak()
    e0, e = np.linalg.eigvalsh(up(0.7, 1.9)), np.linalg.eigvalsh((up(0.7, 1.9) + dn(0.7, 1.9))/2); z = [int((abs(v) < 1e-8).sum()) for v in (e0, e)]
    check('real amplitudes (no spin-orbit coupling): no flat band', z == [15, 0] and e[:5].sum() > 0.01, 'one-electron states of energy 0: %d, not %d; five electrons cost at least %.3f' % (z[1], z[0], e[:5].sum()))
    z = Torus(3, 5, 4).count()[0]; check('one electron fewer: more than 3 states', z > 3, '%d' % z)
    z = sum(len(c) for c in X.sec.values()); check('no repulsion: all states of the flat band', z == 3003, '%d' % z)
    print('peak %.0f MB' % peak()); print('BAD ' + str(bad) if bad else 'OK'); sys.exit(bool(bad))
