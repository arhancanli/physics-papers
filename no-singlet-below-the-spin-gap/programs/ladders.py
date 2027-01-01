# Exact lowest levels of spin-1/2 Heisenberg ladders (J = 1, nearest neighbours), sorted by wave vector and total-spin parity.
# usage: ladders.py LEGS LENGTH p|o      p = periodic along the legs (and across, if LEGS > 2), o = open in both directions
import sys, itertools, resource, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
L, n, pb = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3] == 'p'
N = L*n; s = lambda i, j: (i % n)*L + j % L
B = set()
for i in range(n):
    for j in range(L):
        if i+1 < n or pb: B.add(tuple(sorted((s(i, j), s(i+1, j)))))
        if j+1 < L or (pb and L > 2): B.add(tuple(sorted((s(i, j), s(i, j+1)))))
B = sorted(B)
def sector(up):
    a = np.arange(1 << N, dtype=np.int64); c = np.zeros(1 << N, np.int8)
    for q in range(N): c += ((a >> q) & 1).astype(np.int8)
    return a[c == up]
def ham(st):
    d = np.zeros(len(st)); R = []; C = []
    for a, b in B:
        x = ((st >> a) ^ (st >> b)) & 1; d += .25 - .5*x; w = np.nonzero(x)[0]
        R.append(w); C.append(np.searchsorted(st, st[w] ^ (1 << a) ^ (1 << b)))
    R = np.concatenate(R); C = np.concatenate(C)
    return sp.csr_matrix((np.full(len(R), .5), (R, C)), shape=(len(st),)*2) + sp.diags(d)
def perm(st, f):
    o = np.zeros_like(st)
    for q in range(N): o |= ((st >> q) & 1) << f(q)
    return np.searchsorted(st, o)
def low(H, k):
    if H.shape[0] <= 500: return np.linalg.eigvalsh(H.toarray())[:k]
    return np.sort(sl.eigsh(H, k=k, which='SA', tol=1e-11, ncv=60)[0])
def iso(G, ch, D):      # columns = orbit sums with character ch
    P = np.array(G); rep = P.min(0); r = np.nonzero(rep == np.arange(D))[0]
    col = np.repeat(np.arange(len(r))[None], len(G), 0).ravel(); row = P[:, r].ravel(); v = np.repeat(np.array(ch)[:, None], len(r), 1).ravel()
    V = sp.csr_matrix((v, (row, col)), shape=(D, len(r))); nn = np.sqrt(np.asarray(abs(V).multiply(abs(V)).sum(0)).ravel())
    ok = nn > 1e-9; return V[:, np.nonzero(ok)[0]] @ sp.diags(1/nn[ok])
st = sector(N//2); D = len(st); H = ham(st); flip = np.searchsorted(st, ((1 << N)-1) ^ st)
E1 = low(ham(sector(N//2+1)), 1)[0]; res = []
Tx = [perm(st, lambda q, a=a, b=b: s(q//L+a, q % L+b)) for a in range(n if pb else 1) for b in range(L if (pb or L == 2) else 1)]
ks = [(kx, ky) for kx in range(n if pb else 1) for ky in range(L if (pb or L == 2) else 1)]
for kx, ky in ks:
    if kx > n/2 or ky > L/2: continue
    for par in (1, -1):
        G = []; ch = []; i = 0
        for a in range(n if pb else 1):
            for b in range(L if (pb or L == 2) else 1):
                z = np.exp(-2j*np.pi*(kx*a/n + ky*b/L)); G += [Tx[i], flip[Tx[i]]]; ch += [z, z*par]; i += 1
        V = iso(G, ch, D)
        if V.shape[1] < 2: continue
        h = (V.conj().T @ H @ V).tocsr()
        if abs(h.imag).max() < 1e-12: h = h.real
        e = low(h, 2); even = par == (-1)**(N//2)
        res.append((e[0], e[1], kx, ky, 'even' if even else 'odd'))
E0 = min(r[0] for r in res); gap = E1-E0
ev = [(r[i]-E0, r[2], r[3]) for r in res if r[4] == 'even' for i in (0, 1)]; ev.sort(); od = sorted((r[0]-E0, r[2], r[3]) for r in res if r[4] == 'odd')
pi0 = {r[4]: r[0]-E0 for r in res if r[2] == n/2 and r[3] == 0} if pb else {}
print(f"{L} x {n} {'periodic' if pb else 'open'}: E0/N {E0/N:.6f} spin gap {gap:.5f}; lowest excited even-S (singlet) {ev[1][0]:.5f} at (kx,ky)={ev[1][1:]}; ratio {ev[1][0]/gap:.3f}; lowest odd-S {od[0][0]:.5f} at {od[0][1:]}"
      + (f"; at (pi,0): even {pi0.get('even', np.nan):.4f} odd {pi0.get('odd', np.nan):.4f}" if pi0 else '') + f"; peak {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>(20 if sys.platform == 'darwin' else 10)} MB")
if ev[1][0] < gap-1e-9: print("FAILED: an excited singlet lies below the spin gap"); sys.exit(1)
