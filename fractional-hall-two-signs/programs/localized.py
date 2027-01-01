#!/usr/bin/env python3
"""Localised electrons of the model, FLOATING POINT check (no proof uses it).
Clusters: 'cell'  = one full cell (centre, six triangles, atom p) whose two links close on themselves;
          'pair'  = two full cells without atom p joined by one link.
Every cell has all six triangles.  A state is a matrix psi[up configuration, down configuration].
Run: python localized.py            prints one line per case, last line OK or BAD."""
import sys, resource, itertools, numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import LinearOperator, eigsh
U = 1.0; DEL = U/588; EPS = U/294
w = np.exp(2j*np.pi/3)
bad = []
def peak():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1 << 20)
    if sys.platform != 'darwin': m *= 1024
    if m > 300: print('STOP memory', m); sys.exit(3)
    return m
# ---------- fermions of one spin: n electrons on M orbitals ----------
class Fock:
    def __init__(s, M, n):
        s.M, s.n = M, n
        s.b = np.array(sorted(sum(1 << i for i in c) for c in itertools.combinations(range(M), n)), dtype=np.int64)
        s.occ = np.array([(s.b >> i) & 1 for i in range(M)], dtype=np.int8)      # M x dim
        s.cum = np.vstack([np.zeros((1, len(s.b)), int), np.cumsum(s.occ, axis=0)])
    def one(s, A):
        """sum A_ij c*_i c_j"""
        d = len(s.b); R, C, V = [], [], []
        diag = (np.real(np.diag(A))[:, None]*s.occ).sum(0)
        for i in range(s.M):
            for j in range(s.M):
                if i == j or abs(A[i, j]) < 1e-14: continue
                k = np.nonzero((s.occ[j] == 1) & (s.occ[i] == 0))[0]
                if len(k) == 0: continue
                lo, hi = min(i, j), max(i, j)
                sg = 1 - 2*((s.cum[hi, k] - s.cum[lo+1, k]) % 2)
                R.append(np.searchsorted(s.b, s.b[k] ^ (1 << i) ^ (1 << j)).astype(np.int32)); C.append(k.astype(np.int32)); V.append(A[i, j]*sg)
        m = sp.diags(diag.astype(complex)).tocsr()
        if R: m = m + sp.csr_matrix((np.concatenate(V), (np.concatenate(R), np.concatenate(C))), shape=(d, d))
        return m.tocsr()
# ---------- geometry and modes (spin up); spin down by complex conjugation ----------
def cluster(kind, phase='model'):
    """returns site of each orbital, modes of spin up and spin down: dict name -> vector, incidence list (D, g)"""
    ncell = 1 if kind == 'cell' else 2
    base = 21 if kind == 'cell' else 19
    M = base*ncell; site = []
    def o(c, R, j): return c*base + 1 + 3*R + j
    for c in range(ncell):
        site += [(c, 'q')] + [(c, R, j) for R in range(6) for j in range(3)]
        if kind == 'cell': site += [(c, 'p'), (c, 'p')]
    vec = {'model': np.array([1, w, w*w])/np.sqrt(3), 'same': np.array([1, w, w*w])/np.sqrt(3), 'real': np.array([1, -1, 0])/np.sqrt(2)}[phase]
    def t(c, R):
        v = np.zeros(M, complex); v[[o(c, R, j) for j in range(3)]] = 1/np.sqrt(3); return v
    up = {}; inc = []
    for c in range(ncell):
        v = np.zeros(M, complex); v[c*base] = 1
        for R in range(6):
            for j in range(3): v[o(c, R, j)] = vec[j]
        up['D%d' % c] = v/np.sqrt(7)
    if kind == 'cell':
        for a in range(2):
            v = t(0, a); v[19+a] = 1; up['m%d' % a] = v/np.sqrt(2); inc.append(('D0', 'm%d' % a))
        up['f0'] = (t(0, 2)+t(0, 3))/np.sqrt(2); up['f1'] = (t(0, 4)+t(0, 5))/np.sqrt(2)
        inc += [('D0', 'f0')]*2 + [('D0', 'f1')]*2
    else:
        up['f0'] = (t(0, 2)+t(1, 3))/np.sqrt(2); inc += [('D0', 'f0'), ('D1', 'f0')]
    dn = {k: (v.conj() if phase == 'model' else v) for k, v in up.items()}
    for S in (up, dn):
        G = np.array(list(S.values())); assert np.allclose(G.conj()@G.T, np.eye(len(G)))
    return M, site, up, dn, inc
H2 = None
def hop2(phase):
    """2x2 hopping matrix of the mobile electron: 6(1-P), P a complex projection of rank one; down: conjugate"""
    v = np.array([0.8, 0.6*np.exp(0.9j)]); h = 6*(np.eye(2)-np.outer(v, v.conj()))
    return h, (h.conj() if phase == 'model' else h)
def build(kind, nu, nd, phase='model', u=U, lemma=None, bare=False):
    """LinearOperator for H - E_0 (lemma=None) or for H - eps T - E_0 - lemma*W (Lemma 2)"""
    M, site, up, dn, inc = cluster(kind, phase); loc = [k for k in up if k[0] in 'Df']
    def proj(S, names): return sum((np.outer(S[k], S[k].conj()) for k in names), np.zeros((M, M), complex))
    hu, hd = hop2(phase)
    def onebody(S, h):
        A = 6*U*(np.eye(M)-proj(S, S.keys())) - DEL*proj(S, loc)
        if kind == 'cell' and lemma is None:
            A = A + EPS*sum(h[a, b]*np.outer(S['m%d' % a], S['m%d' % b].conj()) for a in range(2) for b in range(2))
        return A
    Fu, Fd = Fock(M, nu), Fock(M, nd)
    Hu, Hd = Fu.one(onebody(up, hu)), Fd.one(onebody(dn, hd))
    sites = sorted(set(map(str, site))); idx = np.array([sites.index(str(x)) for x in site])
    def nsite(F):
        N = np.zeros((len(sites), len(F.b)), np.float32)
        for i in range(M): N[idx[i]] += F.occ[i]
        return N
    Nu, Nd = nsite(Fu), nsite(Fd)
    Hu = Hu + sp.diags(u*(Nu*(Nu-1)/2).sum(0)); Hd = Hd + sp.diags(u*(Nd*(Nd-1)/2).sum(0))
    V = u*(Nu.T@Nd)
    E0 = -DEL*len(loc); const = -E0; prod = []
    if lemma is not None:
        L = lemma*DEL; c = U/12*lemma
        for S, F, which in ((up, Fu, 0), (dn, Fd, 1)):
            A = L*(np.eye(M)-proj(S, S.keys())) - L*proj(S, loc)
            X = F.one(A)
            if kind == 'cell':
                a, b = F.one(proj(S, ['m0'])), F.one(proj(S, ['m1'])); X = X + c*(a@b)
            if which == 0: Hu = Hu - X
            else: Hd = Hd - X
        const -= L*len(loc)
        n_u = {k: Fu.one(proj(up, [k])) for k in up}; n_d = {k: Fd.one(proj(dn, [k])).T.tocsr() for k in dn}
        prod = [(2*L, n_u[k], n_d[k]) for k in loc]
        for D, g in inc: prod += [(L, n_u[D], n_d[g]), (L, n_u[g], n_d[D])]
        if kind == 'cell': prod += [(c, n_u[a], n_d[b]) for a in ('m0', 'm1') for b in ('m0', 'm1')]
    Hu, HdT = Hu.tocsr(), Hd.T.tocsr(); shp = (len(Fu.b), len(Fd.b))
    def mv(x):
        x = x.reshape(shp); y = Hu@x + x@HdT
        y = y + V*x + const*x
        for cc, a, b in prod: y = y - cc*((a@x)@b)
        return np.asarray(y).reshape(-1)
    n = shp[0]*shp[1]
    return LinearOperator((n, n), matvec=mv, dtype=complex), n
def low(kind, nu, nd, k=6, **kw):
    op, n = build(kind, nu, nd, **kw)
    rng = np.random.default_rng(1); v = rng.normal(size=n)+1j*rng.normal(size=n); v2 = rng.normal(size=n)+1j*rng.normal(size=n)
    assert abs(np.vdot(v2, op.matvec(v)) - np.vdot(op.matvec(v2), v)) < 1e-8*n      # self-adjoint
    if n <= 600:
        A = np.column_stack([op.matvec(e) for e in np.eye(n, dtype=complex)])
        return np.linalg.eigvalsh(A)[:k], n
    k = min(k, n-2)
    return np.sort(eigsh(op, k=k, which='SA', v0=v, ncv=min(n-1, max(40, 3*k)), tol=1e-9, maxiter=20000, return_eigenvectors=False)), n
def count(kind, N, k=6, level=0.0, **kw):
    tot, nxt, info = 0, 9e9, []
    for nd in range(0, N//2+1):
        kk = k(nd) if callable(k) else k
        e, n = low(kind, N-nd, nd, k=kk, **kw); e = e - level; z = int((abs(e) < 1e-7).sum())
        if (e < -1e-7).any(): info.append('NEGATIVE %.3e' % e[0])
        tot += z*(1 if 2*nd == N else 2); r = e[e > 1e-7]
        if len(r): nxt = min(nxt, r[0])
        info.append('(%d,%d):%d low %.5f' % (N-nd, nd, z, r[0] if len(r) else -1)); peak()
    return tot, nxt, '; '.join(info)
def case(name, want, *a, **kw):
    t, nxt, info = count(*a, **kw); ok = (want(t) if callable(want) else t == want)
    if not ok: bad.append(name)
    print('%-52s states at E_0: %2d, next/delta %7.2f  %s | %s' % (name, t, nxt/DEL, 'ok' if ok else 'BAD', info), flush=True)
    return t, nxt
if __name__ == '__main__':
    print('U = 1, delta = 1/588 = %.6f, eps = 1/294; energies relative to E_0' % DEL)
    t, g = case('full cell, 3 localised', 2, 'cell', 3);              assert g >= DEL*(1-1e-6)
    t, g = case('full cell, 3 localised + 1 mobile', 2, 'cell', 4);   assert g >= DEL*(1-1e-6)
    t, g = case('two full cells, one link, 3 localised', 2, 'pair', 3, k=4); assert g >= DEL*(1-1e-6)
    print('controls (each must give another number than 2)')
    case('U = 0', 20, 'cell', 3, k=12, u=0.0)
    case('same phases for both spins (no spin-orbit)', 4, 'cell', 3, phase='same')
    case('real localised mode, same for both spins', 4, 'cell', 3, phase='real')
    case('same phases, with 1 mobile electron', 5, 'cell', 4, phase='same')
    case('2 electrons, one localised mode empty: at E_0', 0, 'cell', 2, k=12); case('   the same, states at E_0 + delta', 8, 'cell', 2, k=12, level=DEL)
    print('stronger repulsion, one-body part unchanged')
    case('U -> 10 U', 2, 'cell', 3, u=10.0); case('U -> U/50 (outside the theorem, for information)', lambda t: True, 'cell', 3, u=0.02)
    print('Lemma 2 in the full cell: lowest eigenvalue of H - eps T - E_0 - W (must be >= 0)')
    for nu, nd in ((2, 1), (2, 2), (3, 1)):
        e, n = low('cell', nu, nd, k=2, lemma=1.0); ok = e[0] > -1e-7
        if not ok: bad.append('lemma')
        print('  sector (%d,%d), dim %d: %.6f %s' % (nu, nd, n, e[0], 'ok' if ok else 'BAD'), flush=True)
    e, n = low('cell', 2, 1, k=2, lemma=1.0, phase='same'); print('  control, same phases: %.6f (must be < 0) %s' % (e[0], 'ok' if e[0] < -1e-7 else 'BAD'))
    if e[0] >= -1e-7: bad.append('control lemma')
    print('peak %.0f MB' % peak()); print('BAD '+str(bad) if bad else 'OK'); sys.exit(bool(bad))
