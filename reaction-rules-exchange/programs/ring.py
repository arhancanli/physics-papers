"""Ring of n orbitals, N = 2q electrons, S_z = M: the matrices of Lemma 2.1 as Kronecker products over (up configurations) x (down configurations).
All matrices have entries >= 0; bond j joins the sites j and j+1 (mod n), bond n-1 is the closing bond."""
import itertools, resource, sys
import numpy as np, scipy.sparse as sp
U, T0, XX = 11.13, 2.4, .05                      # on-site repulsion and hopping unit in eV; hopping amplitude t_j (1 + XX m), m = electrons of the other spin on the bond
KPI, KCL = .028, .092                            # exchange integral K_j = lam KAPPA t_j^2 (1/eV), KAPPA = KPI on the frame, KCL on the bonds that close
d, c, g = 1.1, .8, 2.0                           # hopping of a double bond, a single bond and the new sigma bond in units of T0
REACTIONS = {"butadiene": ([d, c, d, 0], [0, d, 0, g]), "ethenes": ([d, 0, d, 0], [0, g, 0, g]), "hexatriene": ([d, c, d, c, d, 0], [0, d, c, d, 0, g]),
             "dielsalder": ([d, c, d, 0, d, 0], [0, d, 0, g, 0, g]), "octatetraene": ([d, c, d, c, d, c, d, 0], [0, d, c, d, c, d, 0, g])}
def peak():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss; m = m / 2**20 if sys.platform == "darwin" else m / 2**10
    if m > 280: sys.exit("FAIL memory %.0f MB" % m)
    return m
def configs(n, k): return sorted(sum(1 << i for i in s) for s in itertools.combinations(range(n), k))
class Ring:
    def __init__(o, n, q, M):
        o.n, o.q, o.M, o.allowed = n, q, M, (-1)**(q + M - 1); o.up, o.dn = configs(n, q + M), configs(n, q - M); a, b = len(o.up), len(o.dn); o.dim = a * b
        bit = lambda L: np.array([[s >> i & 1 for i in range(n)] for s in L]).reshape(len(L), n); o.nu, o.nd = bit(o.up), bit(o.dn)
        o.occ = (o.nu[:, None, :] + o.nd[None, :, :]).reshape(-1, n); o.h, o.P, o.pairs = [], [], []          # h[j][m], P[j], number of parallel pairs on bond j
        for j in range(n):
            i = (j + 1) % n; bu, bd = o.move(o.up, i, j), o.move(o.dn, i, j); cu, cd = o.nu[:, i] + o.nu[:, j], o.nd[:, i] + o.nd[:, j]
            o.h.append([(sp.kron(bu, sp.diags((cd == m) * 1.)) + sp.kron(sp.diags((cu == m) * 1.), bd)).tocsr() for m in (0, 1, 2)])
            o.P.append(sp.kron(bu, bd).tocsr()); o.pairs.append(((cu == 2)[:, None] * 1. + (cd == 2)[None, :]).reshape(-1))
    @staticmethod
    def move(L, i, j):
        ix = {s: k for k, s in enumerate(L)}; m = 1 << i | 1 << j; e = [(ix[s ^ m], k) for k, s in enumerate(L) if (s >> i & 1) != (s >> j & 1)]
        return sp.csr_matrix((np.ones(len(e)), tuple(zip(*e))), shape=(len(L),) * 2) if e else sp.csr_matrix((len(L),) * 2)
    def splus(o):
        "S+ to the sector with one more up electron (None if that sector is empty)"
        if o.q + o.M == o.n or o.q == o.M: return None
        A, B = configs(o.n, o.q + o.M + 1), configs(o.n, o.q - o.M - 1); ia, ib = {s: k for k, s in enumerate(A)}, {s: k for k, s in enumerate(B)}; e = []
        for x, u in enumerate(o.up):
            for y, w in enumerate(o.dn):
                for i in range(o.n):
                    if w >> i & 1 and not u >> i & 1: low = (1 << i) - 1; e.append((ia[u | 1 << i] * len(B) + ib[w ^ 1 << i], x * len(o.dn) + y, (-1)**(bin(u & low).count("1") + bin(w & low).count("1") + o.q + o.M)))
        r, k, v = zip(*e); return sp.csr_matrix((v, (r, k)), shape=(len(A) * len(B), o.dim), dtype=float)
    def even(o):
        "M = 0: orthonormal basis of the vectors that are symmetric under up <-> down (total spin 0, 2, ...)"
        k = len(o.up); e = [(x * k + y, x * k + y, 1.) if x == y else None for x in range(k) for y in range(x, k)]; cols = []
        for x in range(k):
            for y in range(x, k): cols.append([(x * k + y, 1.)] if x == y else [(x * k + y, .5**.5), (y * k + x, .5**.5)])
        r, q, v = zip(*[(i, j, v) for j, cc in enumerate(cols) for i, v in cc]); return sp.csr_matrix((v, (r, q)), shape=(o.dim, len(cols)))
def ohno(n, r):
    R = lambda k: r * np.sin(np.pi * k / n) / np.sin(np.pi / n); return np.array([[U / np.sqrt(1 + (U * R(abs(i - j)) / 14.397)**2) for j in range(n)] for i in range(n)])
def ppp(o, r): x = o.occ - 1.; return .5 * np.einsum('xi,ij,xj->x', x, ohno(o.n, r), x)
def path(name, s):
    p, q = np.array(REACTIONS[name]); t = T0 * ((1 - s) * p + s * q); return t, np.where(p == 0, KCL, KPI) * t * t
def parts(o, t, K, V, xx=XX):
    "D0 = V - K pairs (diagonal), h, h with the sign of the closing bond, P"
    H = [t[j] * (o.h[j][0] + (1 + xx) * o.h[j][1] + (1 + 2 * xx) * o.h[j][2]) for j in range(o.n)]; h = sum(H[1:], H[0]); return V - sum(K[j] * o.pairs[j] for j in range(o.n)), h, h - 2 * H[-1], sum(K[j] * o.P[j] for j in range(o.n))
def ham(o, t, K, V, eta, xx=XX): D0, h, sh, P = parts(o, t, K, V, xx); return (sp.diags(D0) - (h if eta == o.allowed else sh) + P).tocsr()
def star(o, t, K, V, xx=XX):
    "smallest ratio (Q D^-1 Q^T)_xy / P_xy over the entries of P (best of five weights): condition (3.1) holds if it is >= 1.  FLOATING POINT"
    import scipy.sparse.linalg as sl
    D0, h, _, P = parts(o, t, K, V, xx); H = (sp.diags(D0) - h - P).tocsr(); P = P.tocsr(); P.eliminate_zeros()
    e = np.linalg.eigvalsh(H.toarray())[0] if o.dim < 450 else sl.eigsh(H, k=1, which="SA", v0=np.ones(o.dim), tol=1e-9)[0][0]
    D = D0 - e + 1e-7; q = h.tocoo(); best = 0.
    for p in (0., .5, 1., 1.5, 2.):
        Q = sp.csr_matrix((q.data / (1 + (D[q.row] / D[q.col])**p), (q.row, q.col)), shape=q.shape); C = (Q @ sp.diags(1 / D) @ Q.T).tocsr(); r = np.asarray(C[P.nonzero()]).ravel() / P.data; best = max(best, r.min())
    return best
def low(o, t, K, V, eta, k=1, xx=XX): return np.linalg.eigvalsh(ham(o, t, K, V, eta, xx).toarray())[:k]
def spin(o, t, K, V, eta, k=1, xx=XX):
    "lowest k levels of total spin exactly M (each multiplet once): the levels of higher spin are lifted by 1000 S_- S_+"
    if not hasattr(o, "lift"): sp_ = o.splus(); o.lift = 0. if sp_ is None else 1e3 * (sp_.T @ sp_).toarray()
    return np.linalg.eigvalsh(ham(o, t, K, V, eta, xx).toarray() + o.lift)[:k]
