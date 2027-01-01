# Hall reading of uneven films by finite elements (triangles, linear functions), two formulations. Unit square, sheet tensor per cell.
# h = (rho_yx - rho_xy)/2 is the local Hall resistance (positive for holes, field towards the reader). Contacts 1, 2, 3, 4 counter-clockwise.
# reading R_A = [V_24 (current 1 to 3) - V_13 (current 2 to 4)]/2 per unit current, same field. Claim: R_A = sum of h times weight, weight >= 0, sum 1.
# film.py            all tests, exit 0 if all pass
# film.py control k  (k = 1 .. 5) breaks one condition; must print FAIL and exit 1
import sys, resource
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
ONE = np.eye(2); ROT = np.array([[0., -1.], [1., 0.]]); Q = np.array([[0., 1.], [-1., 0.]])   # J = Q grad psi
class Mesh:
    def __init__(s, n, hole=None):
        s.n = n; N = n + 1; X, Y = np.meshgrid(np.arange(N), np.arange(N), indexing='ij'); s.id = d = np.arange(N * N).reshape(N, N); s.P = np.c_[X.ravel(), Y.ravel()] / n
        a, b, c, e = d[:-1, :-1].ravel(), d[1:, :-1].ravel(), d[1:, 1:].ravel(), d[:-1, 1:].ravel()
        s.T = np.concatenate([np.c_[a, b, c], np.c_[a, c, e]]); s.cell = np.tile(np.arange(n * n), 2)
        s.hole = np.zeros((n, n), int) if hole is None else hole; k = s.hole.ravel()[s.cell] == 0; s.T, s.cell = s.T[k], s.cell[k]
        q = s.P[s.T]; r = lambda i: q[:, (i + 1) % 3] - q[:, (i + 2) % 3]; s.A = np.full(len(s.T), .5 / n**2); s.G = np.stack([np.c_[r(i)[:, 1], -r(i)[:, 0]] for i in range(3)], 1) / (2 * s.A[:, None, None])
        s.rim = np.array([d[i, 0] for i in range(n)] + [d[n, j] for j in range(n)] + [d[i, n] for i in range(n, 0, -1)] + [d[0, j] for j in range(n, 0, -1)])   # counter-clockwise
    def matrix(s, t, stream):
        g = s.G @ (Q.T if stream else ONE); M = np.einsum('eia,eab,ejb->eij', g, t[s.cell], g) * s.A[:, None, None]
        return sp.csr_matrix((M.ravel(), (np.repeat(s.T, 3, 1).ravel(), np.tile(s.T, (1, 3)).ravel())), shape=(len(s.P),) * 2)
def tie(groups, N):
    """matrix of the map (free unknowns) -> (nodes); nodes of one group share one value"""
    m = np.arange(N)
    for g in groups: m[g] = g[0]
    u, j = np.unique(m, return_inverse=True); return sp.csr_matrix((np.ones(N), (np.arange(N), j)), shape=(N, len(u)))
def cross(a, b): return a[:, 0] * b[:, 1] - a[:, 1] * b[:, 0]
def grad(M, u): return np.einsum('eia,ei->ea', M.G, u[M.T])
def stream(M, rho, arcs, second=None):
    """arcs: four pairs (first, last rim index). Returns reading, weights, share of rows with a positive off-diagonal entry. second: tensor used for J' (control)."""
    L = len(M.rim); N = len(M.P); k = np.arange(L); ramp = lambda a: np.clip((k - a[0]) / (a[1] - a[0]), 0, 1)
    p = [-ramp(arcs[0]) + ramp(arcs[2]), -ramp(arcs[1]) + ramp(arcs[3])]
    B = tie([np.unique(M.T.shape and np.r_[M.id[:-1, :-1][M.hole == c], M.id[1:, :-1][M.hole == c], M.id[1:, 1:][M.hole == c], M.id[:-1, 1:][M.hole == c]]) for c in range(1, M.hole.max() + 1)], N)
    onrim = np.zeros(N, bool); onrim[M.rim] = True; fixed = (B.T @ onrim) > 0; out = []
    for q, t in ((0, rho), (1, rho if second is None else second)):
        K = (B.T @ M.matrix(t, True) @ B).tocsr(); v = np.zeros(N); v[M.rim] = p[q]; x = np.zeros(B.shape[1]); x[fixed] = (B.T @ v)[fixed] / (B.T @ onrim)[fixed]
        f = ~fixed; x[f] = sl.spsolve(K[f][:, f].tocsc(), -K[f][:, fixed] @ x[fixed]); out.append((x, K)); 
        if q == 0: o = K[f].tocoo(); rows = np.flatnonzero(f); pos = (o.data > 1e-12 * abs(o.data).max()) & (rows[o.row] != o.col); bad = len(np.unique(o.row[pos])) / f.sum()
    (x, K), (y, K2) = out; read = (y @ (K @ x) - x @ (K2 @ y)) / 2
    return read, cross(grad(M, B @ x), grad(M, B @ y)) * M.A, bad
def potential(M, layers, load, groups=()):
    """layers: list of conductance tensors, joined where groups say so; load: four vectors over the nodes of all layers (how contact k feeds)."""
    N = len(M.P); K = sp.block_diag([M.matrix(s, False) for s in layers]).tocsr(); B = tie(groups, N * len(layers)); K = (B.T @ K @ B).tocsc(); b = B.T @ (load[0] - load[2]); c = B.T @ (load[1] - load[3])
    use = np.flatnonzero(abs(K).sum(1).A1 > 0 if hasattr(abs(K).sum(1), 'A1') else np.asarray(abs(K).sum(1)).ravel() > 0)[1:]; lu = sl.splu(K[use][:, use]); u = np.zeros(B.shape[1]); v = u.copy(); u[use] = lu.solve(b[use]); v[use] = lu.solve(c[use])
    U, V = (B @ u).reshape(len(layers), N), (B @ v).reshape(len(layers), N); w = []
    for s, x, y in zip(layers, U, V): w.append(np.linalg.det(s)[M.cell] * cross(grad(M, x), grad(M, y)) * M.A)     # J x J' = det(sigma) E x E'
    return (c @ u - b @ v) / 2, w
def up(f, n): m = n // f.shape[0]; return np.kron(f, np.ones((m, m))).ravel()
def tensor(l1, l2, a, h): c, s = np.cos(a), np.sin(a); R = np.stack([np.stack([c, -s], -1), np.stack([s, c], -1)], -2); D = np.zeros(R.shape); D[..., 0, 0] = l1; D[..., 1, 1] = l2; return R @ D @ np.swapaxes(R, -1, -2) + h[..., None, None] * ROT
ARC = lambda n: [(n // 8, n // 4), (n + n // 2, n + 3 * n // 4), (2 * n + n // 2, 2 * n + 5 * n // 8), (3 * n + n // 4, 3 * n + n // 2)]
def verdict(name, read, w, lo, hi, tol=1e-9, neg=1e-9, show=True):
    sh = -w[w < 0].sum(); ok = lo - tol <= read <= hi + tol and sh <= neg and abs(w.sum() - 1) < 1e-9
    if show or not ok: print('  %s %s: reading %.5g, local %.5g .. %.5g, negative share %.2g, total weight %.6f' % ('ok  ' if ok else 'FAIL', name, read, lo, hi, sh, w.sum()))
    return ok
def random_film(rng, full):
    c = 8; l = np.exp(rng.normal(0, 1.5, (c, c))); r = np.exp(rng.normal(0, .5, (c, c))) if full else 1.; a = rng.uniform(0, np.pi, (c, c)) * full
    return l, l * r, a, l * (rng.normal(0, 2, (c, c)) if full else rng.uniform(-1, 1, (c, c)))
def film(n, f): return tensor(up(f[0], n), up(f[1], n) if np.ndim(f[1]) else up(f[0], n), up(f[2], n), up(f[3], n))
def inside(n, d, frame=None, S=1.):
    """uniform conductance (frame: outer frame of width `frame` cells with conductance S), contacts at distance d from both sides of each corner"""
    M = Mesh(n); k = round(d * n); L = []
    for i, j in ((k, k), (n - k, k), (n - k, n - k), (k, n - k)): e = np.zeros(len(M.P)); e[M.id[i, j]] = 1; L.append(e)
    s = np.ones((n, n))
    if frame: s[:] = S; s[frame:-frame, frame:-frame] = 1
    return M, L, s.ravel()
def tests():
    rng = np.random.default_rng(1); ok = []; n = 48; M = Mesh(n); arcs = ARC(n); big = 0
    print('1. 60 films, isotropic resistance |h| <= rho: no mesh error possible in the sign (rows of the matrix are averages)'); m = 0
    for _ in range(60): f = random_film(rng, 0); big = max(big, f[0].max() / f[0].min()); r, w, bad = stream(M, film(n, f), arcs); e = abs(r - (up(f[3], n)[M.cell] * w).sum()); m = max(m, e, -w.min()); ok.append(verdict('film', r, w, f[3].min(), f[3].max(), 1e-9, 1e-11, False) and e < 1e-9 * (1 + abs(r)) and bad == 0)
    print('  passed %d of 60; largest violation of identity or sign %.1e; largest ratio of resistances in one film %.0f' % (sum(ok), m, big))
    print('2. 12 films, tilted anisotropic tensors, Hall angles up to about tan = 10: reading against local values; negative share (mesh error) at 24, 48, 96 cells'); q = []; cnt = 0
    for _ in range(12):
        f = random_film(rng, 1); row = []
        for k in (24, 48, 96): Mk = Mesh(k); r, w, _ = stream(Mk, film(k, f), ARC(k)); row.append(-w[w < 0].sum()); good = f[3].min() <= r <= f[3].max() and abs(r - (up(f[3], k)[Mk.cell] * w).sum()) < 1e-8 * (1 + abs(r)) and abs(w.sum() - 1) < 1e-9; cnt += good
        q.append(row)
    q = np.array(q); print('  readings inside: %d of 36; negative share mean %.4f %.4f %.4f, largest %.4f %.4f %.4f' % ((cnt,) + tuple(q.mean(0)) + tuple(q.max(0)))); ok.append(cnt == 36 and q.mean(0)[2] < .6 * q.mean(0)[0])
    print('3. second formulation (potentials, ideal electrodes of finite width) against the first (given current density), and film turned over in the field (reciprocity)')
    l = np.exp(rng.normal(0, .7, (8, 8))); h = l * rng.normal(0, .5, (8, 8)); f = (l, l, 0 * l, h); rs = []
    for k in (24, 48, 96):
        Mk = Mesh(k); t = film(k, f); A = ARC(k); el = []
        for a in A: e = np.zeros(len(Mk.P)); i = np.arange(a[0], a[1] + 1); g = np.ones(len(i)); g[[0, -1]] = .5; e[Mk.rim[i]] = g / g.sum(); el.append(e)
        s = np.linalg.inv(t); r0 = stream(Mk, t, A)[0]; r1, w1 = potential(Mk, [s], el); groups = [Mk.rim[a[0]:a[1] + 1] for a in A]; r2, w2 = potential(Mk, [s], el, groups)
        st = np.swapaxes(s, 1, 2); uB = potential(Mk, [s], el)[0]; uT = potential(Mk, [st], el)[0]; rs.append((r0, r1, r2, w2[0].sum())); ok.append(abs(uB + uT) < 1e-9)
    for k, z in zip((24, 48, 96), rs): print('  %d cells: stream function %.5f, potential %.5f, ideal electrodes %.5f with total weight %.4f' % ((k,) + z))
    ok.append(abs(rs[2][0] - rs[2][1]) < .02 * abs(h).max() and 0 < rs[2][3] <= 1)
    print('4. holes (insulating) and islands without resistance, contacts on the outer rim'); hole = np.zeros((48, 48), int); hole[10:18, 12:30] = 1; hole[28:40, 8:14] = 2; hole[30:36, 28:40] = 3; Mh = Mesh(48, hole); cnt = 0; worst = 0; isl = []
    for _ in range(20):
        f = random_film(rng, 0); r, w, bad = stream(Mh, film(48, f), arcs); hh = up(f[3], 48)[Mh.cell]; cnt += verdict('holes', r, w, hh.min(), hh.max(), 1e-9, 1e-11, False) and bad == 0
        t = film(48, f); t[hole.ravel() > 0] = 1e-7 * ONE; r, w, _ = stream(M, t, arcs); g = hole.ravel()[M.cell] == 0; hh = up(f[3], 48)[M.cell]; cnt += verdict('islands', r, w, min(0, hh[g].min()), max(0, hh[g].max()), 1e-6, 1e-9, False); isl.append(w[g].sum())
    print('  passed %d of 40; weight left to the film between islands %.3f .. %.3f' % (cnt, min(isl), max(isl))); ok.append(cnt == 40)
    print('5. two different layers joined only at the four electrodes on the rim'); cnt = 0; tot = []; el = []; a2 = [M.rim[a[0]:a[1] + 1] for a in arcs]; N = len(M.P)
    for g in a2: e = np.zeros(2 * N); e[g[0]] = 1; el.append(e)
    for _ in range(20):
        fs = [random_film(rng, 0) for _ in '12']; r, w = potential(M, [np.linalg.inv(film(48, f)) for f in fs], el, [np.r_[g, g + N] for g in a2]); hh = [up(f[3], 48)[M.cell] for f in fs]; e = abs(r - sum((a * b).sum() for a, b in zip(hh, w))); neg = -sum(x[x < 0].sum() for x in w); tot.append(sum(x.sum() for x in w)); cnt += e < 1e-9 and neg < 1e-3 and min(0, min(x.min() for x in hh)) <= r <= max(0, max(x.max() for x in hh))
    print('  passed %d of 20; sum of all weights %.3f .. %.3f' % (cnt, min(tot), max(tot))); ok.append(cnt == 20)
    print('6. contacts inside (square, d from both sides of each corner), uniform conductance: W+/W- by finite elements; closed formula 36.06 (d = 1/8), 6.583 (d = 1/4)')
    for d, v in ((1 / 8, 36.06), (1 / 4, 6.583)): Mi, L, s = inside(96, d); w = potential(Mi, [s[:, None, None] * ONE], L)[1][0]; r = w[w > 0].sum() / -w[w < 0].sum(); print('  d %.3f: %.2f' % (d, r)); ok.append(abs(r / v - 1) < .1)
    print('7. false sign with contacts inside, d = 1/8, every local value negative')
    for B in (.001, .1): Mi, L, s = inside(96, 1 / 8, 11, 20.); h = -B * np.ones(96 * 96) / s; r = potential(Mi, [np.linalg.inv(ONE / s[:, None, None] + h[:, None, None] * ROT)], L)[0] / B; r2 = potential(Mi, [np.linalg.inv(ONE / s[:, None, None] - B * ROT)], L)[0] / B; print('  tan %.3f in the middle; frame of 11 cells with 20 times the conductance: reading/field %.4f (density 20 times, mobility uniform), %.4f (density uniform, mobility 20 times)' % (B, r, r2)); ok.append(r2 > 0)
    w = (lambda z: z)(potential(*(lambda q: (q[0], [q[2][:, None, None] * ONE], q[1]))(inside(96, 1 / 8)))[1][0]); Mi, L, s = inside(96, 1 / 8); cw = np.bincount(Mi.cell, w, 96 * 96); h = -np.where(cw < 0, 60., 1.) * 1e-3; r = potential(Mi, [np.linalg.inv(ONE[None] + h[:, None, None] * ROT)], L)[0] * 1e3; print('  uniform conductance, density 60 times smaller where the weight is negative: reading/field %.4f' % r); ok.append(r > 0)
    print('8. cross with arms of width a and length 3 a, contact on the centre line of each arm at distance L from the crossing, uniform conductance: W+/W-'); hole = np.zeros((140, 140), int); z = np.r_[0:60, 80:140]; hole[np.ix_(z, z)] = 1; Mc = Mesh(140, hole); last = 0
    for k in (10, 20, 30, 40):
        el = []
        for i, j in ((60 - k, 70), (70, 60 - k), (80 + k, 70), (70, 80 + k)): e = np.zeros(len(Mc.P)); e[Mc.id[i, j]] = 1; el.append(e)
        w = potential(Mc, [np.tile(ONE, (140 * 140, 1, 1))], el)[1][0]; v = w[w > 0].sum() / -w[w < 0].sum(); print('  L/a %.2f: %.0f' % (k / 20, v)); ok.append(v > last); last = v
    return all(ok)
def control(k):
    rng = np.random.default_rng(5); n = 48; M = Mesh(n); A = ARC(n); f = random_film(rng, 0); t = film(n, f); lo, hi = f[3].min(), f[3].max()
    if k == 1: print('control 1: neighbouring contacts as a current pair (order 1, 3, 2, 4)'); r, w, _ = stream(M, t, [A[0], A[2], A[1], A[3]]); return verdict('wrong order', r, w, lo, hi)
    if k == 2: print('control 2: J at field B, J\' at field -B inside the weight'); f = random_film(rng, 1); t = film(n, f); r, w, _ = stream(M, t, A, np.swapaxes(t, 1, 2)); return verdict('two fields', (up(f[3], n)[M.cell] * w).sum(), w, lo, hi)
    if k == 3:
        print('control 3: all four contacts on the edge of a hole, uniform n-type film'); hole = np.zeros((n, n), int); hole[16:32, 16:32] = 1; Mh = Mesh(n, hole); L = []
        for i, j in ((24, 16), (32, 24), (24, 32), (16, 24)): e = np.zeros(len(M.P)); e[M.id[i, j]] = 1; L.append(e)
        h = -.1; r, w = potential(Mh, [np.tile(np.linalg.inv(ONE + h * ROT), (n * n, 1, 1))], L); return verdict('on a hole', r, w[0], h, h)
    if k == 4: print('control 4: contacts inside, d = 1/4, conducting frame, uniform n-type density'); Mi, L, s = inside(n, 1 / 4, 11, 20.); h = -.1; r, w = potential(Mi, [np.linalg.inv(ONE / s[:, None, None] + h * ROT)], L); return verdict('inside', r, w[0], h, h)
    if k == 5: print('control 5: sign of the local value entered with the wrong sign'); r, w, _ = stream(M, t, A); print('  identity error %.3g' % abs(r + (up(f[3], n)[M.cell] * w).sum())); ok = abs(r + (up(f[3], n)[M.cell] * w).sum()) < 1e-9; print('  ok' if ok else '  FAIL'); return ok
if __name__ == '__main__':
    good = control(int(sys.argv[2])) if len(sys.argv) > 2 else tests(); m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss; print('peak memory %d MB' % (m / (1 << 20 if sys.platform == 'darwin' else 1 << 10))); print('PASS' if good else 'FAIL'); sys.exit(0 if good else 1)
