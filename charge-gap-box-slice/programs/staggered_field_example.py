"""Worked example: ring of L sites, half filling, hopping t = 1, neighbour repulsion V, site energies -U/2, +U/2.
Evaluates in ONE ring  (i) the box criterion a + 2b < 1,  (ii) the one-slice lower bound,  (iii) the spectral upper bound,
and compares with the charge gap of the same ring. Floating point.
V = 0: determinants (any L).  V != 0: sparse matrices in the sectors N, N-1 (L <= 16).
usage: python staggered_field_example.py check | det L 0 [FIELDS] | ed L V [FIELDS]   FIELDS = 2,4,8 (table) or 2:12:0.1 (smallest field)
"""
import sys, resource
import numpy as np
DT = .05; TMAX = 12.

def ring_h(L, U, N):
    h = np.zeros((L, L)); s = 1. if N % 2 else -1.
    for x in range(L):
        y = (x+1) % L; v = -1. if y else -s
        h[x, y] += v; h[y, x] += v
        h[x, x] = -U/2 if x % 2 == 0 else U/2
    return h

def lines_det(L, V, U, taus, slices=None):
    """G^-_tau(x,z), x = L/2 or L/2+1 (low, high site), all z, as exact determinants"""
    N = L//2; e, P = np.linalg.eigh(ring_h(L, U, N)); E = e[:N].sum(); P = P[:, :N]
    e1, W = np.linalg.eigh(ring_h(L, U, N-1)); E1 = e1[:N-1].sum()
    def removed(z):
        M = P.copy(); M[:z] *= -1; r = M[z].copy(); a = np.linalg.norm(r)
        v = r/a; v[0] += 1. if v[0] >= 0 else -1.; v /= np.linalg.norm(v)
        M = M-2*np.outer(M @ v, v); return a, (W.T @ M[:, 1:])
    R = [removed(z) for z in range(L)]; A = np.array([r[0] for r in R]); Q = np.array([r[1] for r in R])
    x0 = L//2-(L//2) % 2; G = np.zeros((2, L, len(taus)))
    for i, tau in enumerate(taus):
        w = np.exp(-tau*(e1-E/(N-1)))[:, None]
        for c in (0, 1):
            d = np.linalg.slogdet(np.matmul((Q[x0+c]*w).T[None], Q))
            G[c, :, i] = A[x0+c]*A*np.exp(d[1])
    n = np.array([A[x0]**2, A[x0+1]**2])
    return x0, n, float(G[0, x0+1, 0]), G, 2*(E1-E)

def sector(L, N):
    s = np.arange(2**L, dtype=np.int64); c = np.zeros(2**L, dtype=np.int8)
    for x in range(L): c += ((s >> x) & 1).astype(np.int8)
    return s[c == N]

def ham(L, V, U, N):
    import scipy.sparse as sp
    s = sector(L, N); m = len(s); d = np.zeros(m); H = None
    bit = lambda x: (s >> x) & 1
    for x in range(L):
        d += (-U/2 if x % 2 == 0 else U/2)*bit(x)+V*bit(x)*bit((x+1) % L)-V*bit(x)
    H = sp.diags(d).tocsr()
    for x in range(L):
        y = (x+1) % L; j = np.where(bit(x) != bit(y))[0]
        i = np.searchsorted(s, s[j] ^ ((1 << x) | (1 << y)))
        H = H-sp.csr_matrix((np.ones(len(j)), (i, j)), shape=(m, m))
    return s, H

def lines_ed(L, V, U, taus):
    """the same with V; the term -V n is the chemical potential of the particle-hole symmetric point"""
    from scipy.sparse.linalg import eigsh, expm_multiply
    import scipy.sparse as sp
    N = L//2; s, H = ham(L, V, U, N); s1, H1 = ham(L, V, U, N-1)
    w, v = eigsh(H, k=1, which='SA', v0=np.ones(len(s)), tol=1e-12); E = w[0]; f = np.abs(v[:, 0])
    E1 = eigsh(H1, k=1, which='SA', v0=np.ones(len(s1)), tol=1e-12)[0][0]
    def rem(z):
        j = np.where((s >> z) & 1)[0]; u = np.zeros(len(s1)); u[np.searchsorted(s1, s[j] ^ (1 << z))] = f[j]; return u
    R = np.array([rem(z) for z in range(L)]); x0 = L//2-(L//2) % 2
    G = np.zeros((2, L, len(taus))); A = H1-E*sp.identity(len(s1)); tr = A.diagonal().sum()
    for c in (0, 1):
        u = R[x0+c].copy(); G[c, :, 0] = R @ u
        for i in range(1, len(taus)):
            u = expm_multiply(-(taus[i]-taus[i-1])*A, u, traceA=-(taus[i]-taus[i-1])*tr); G[c, :, i] = R @ u
    n = (R**2).sum(1); return x0, np.array([n[x0], n[x0+1]]), float(R[x0] @ R[x0+1]), G, 2*(E1-E)

def evaluate(L, taus, data, rmax):
    """class c = 0: low site, 1: high site. G^+ of a site = G^- of its neighbour (exchange of particles and holes)."""
    x0, n, k, Gm, gap = data; m = len(taus); dt = taus[1]
    Gm = np.maximum(Gm, 0)
    def line(c, d): return Gm[c, (x0+c+d) % L]                     # G^-_tau(x, x+d)
    def cum(y): return np.concatenate([[0], np.cumsum((y[1:]+y[:-1])/2*dt)])
    nz = lambda c, d: n[(c+d) % 2]
    out = {}
    for r in range(rmax+1):
        part = np.zeros((2, 2, m, 2))                              # class, direction (0: G^-, 1: G^+), time, (a, b)
        for c in (0, 1):
            for dr in (0, 1):
                cc = c if dr == 0 else 1-c
                a = sum(cum(line(cc, e)) for e in (-r, r))
                b = np.sqrt(k)*sum(cum(np.sqrt(line(cc, e))) for e in (-r, r, -r-1, r+1))
                b = b+sum(np.sqrt((nz(c, d) if dr == 0 else 1-nz(c, d))*line(cc, d)) for d in range(-r, r+1))
                part[c, dr, :, 0], part[c, dr, :, 1] = a, b
        s = part[..., 0]+2*part[..., 1]
        crit = max(s[c, 0, 1:].min()+s[c, 1, 1:].min() for c in (0, 1)); best = (0., 0.)
        for j in range(1, m):
            q = 0.
            for c in (0, 1):
                i0, i1 = 1+s[c, 0, 1:j+1].argmin(), 1+s[c, 1, 1:j+1].argmin()
                a, b = part[c, 0, i0]+part[c, 1, i1]; q = max(q, b+np.sqrt(a+b*b))
            if q < 1: best = max(best, (4/taus[j]*np.log(1/q), taus[j]))
        out[r] = (crit, *best)
    dens = np.where((np.arange(L)-x0) % 2 == 0, n[0], n[1])[:, None]
    Bm = np.array([np.sqrt(dens*Gm[c]).sum(0) for c in (0, 1)]).max(0)
    with np.errstate(divide='ignore'):
        low = 2/taus[1:]*np.log(1/(4*Bm[1:]**2))                   # B^+ = B^- by the exchange symmetry
        up = 1/taus[1:]*np.log(n[0]*n[1]/(line(0, 0)[1:]*line(1, 0)[1:]))
    return gap, n, k, out, low, up

if __name__ == '__main__':
    mode = sys.argv[1]; taus = np.arange(0, TMAX*(2 if mode == 'det' else 1)+DT/2, DT)
    if mode == 'check':
        for U in (1., 5.):
            a, b = lines_det(8, 0, U, taus[:60]), lines_ed(8, 0., U, taus[:60])
            print('determinants against sparse matrices, L = 8, U =', U, ': largest difference', f"{abs(a[3]-b[3]).max():.1e}", 'gaps', round(a[4], 9), round(b[4], 9))
    else:
        L, V = int(sys.argv[2]), float(sys.argv[3]); f = lines_det if mode == 'det' else lines_ed
        rmax = 4 if mode == 'ed' else 10
        if len(sys.argv) > 4 and ':' in sys.argv[4]:               # smallest field: FROM:TO:STEP
            lo, hi, st = (float(x) for x in sys.argv[4].split(':')); grid = np.arange(lo, hi+st/2, st)
            tab = []
            for U in grid:
                d = evaluate(L, taus, f(L, V, U, taus), rmax); tab.append([d[3][r][0] < 1 for r in d[3]]+[d[4].max() > 0])
            tab = np.array(tab); print(f"ring L = {L}, V = {V} t, U from {lo} to {hi} in steps of {st}: smallest U from which on the bound holds at every grid point")
            for j in range(tab.shape[1]):
                bad = np.where(~tab[:, j])[0]; i = bad[-1]+1 if len(bad) else 0
                print(('box r = %d' % j if j <= rmax else 'one slice, T <= %g' % taus[-1]), ': U =', round(grid[i], 3) if i < len(grid) else 'above the range')
            sys.exit()
        Us = [float(x) for x in sys.argv[4].split(',')] if len(sys.argv) > 4 else [1, 2, 3, 4, 6, 8, 12]
        pick = [np.argmin(abs(taus-T)) for T in (2., 4., 8., 12.)]
        print(f"ring L = {L}, V = {V} t, half filling; slices at tT = 2, 4, 8, 12")
        for U in Us:
            gap, n, k, out, low, up = evaluate(L, taus, f(L, V, U, taus), rmax)
            print(f"U {U:5.2f} gap {gap:8.4f} n_low {n[0]:.4f} k {k:.4f} | a+2b r=0..: "+' '.join(f"{out[r][0]:.3f}" for r in out))
            print("      box bound on the gap (r, T): "+' '.join(f"{out[r][1]:.2f}({out[r][2]:.1f})" for r in out if out[r][1] > 0)
                  + " | slice lower "+' '.join(f"{low[i-1]:.2f}" for i in pick)+" upper "+' '.join(f"{up[i-1]:.2f}" for i in pick), flush=True)
    print("peak MB", round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))
