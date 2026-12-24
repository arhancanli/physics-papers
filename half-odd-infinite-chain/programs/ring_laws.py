# Test program 1 (floating point, no proof). For ring ground states psi of several chains it computes
#   n*(E1-E0)   n times the distance of the two lowest levels,
#   ratio       <o^4>/<o^2>^2 for the ring average o = (1/n) sum (-1)^x S_x.S_(x+1); 3 for a Gaussian law, 1 for a law with two values +m and -m,
#   n*cost      n times the energy of the trial vector f(o)psi above E0; f = -1 for t < -r/2, +1 for t > r/2, sin(pi t/r) between, r = sqrt<o^2>.
# Chains: Heis (Heisenberg), MG (Heisenberg plus 1/2 between second neighbours, exactly dimerised), Proj (minus (2S+1) times the singlet projection).
# Sparse matrices in the sectors of fixed magnetisation. Expected memory: below 280 MB.
import sys, resource
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
LIMIT = 290e6
def memory():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * (1 if sys.platform == 'darwin' else 1024)
    if m > LIMIT: print('STOP: memory', m / 1e6); sys.exit(1)
    return m / 1e6
def two_site(S2, kind):                                  # list of (a, b, a', b', value) for one bond, digits 0..2S
    d, S, out = S2 + 1, S2 / 2, []
    if kind == 'dot':
        for a in range(d):
            for b in range(d):
                out.append((a, b, a, b, (a - S) * (b - S)))
                for x, y, up in ((a + 1, b - 1, 1), (a - 1, b + 1, -1)):
                    if 0 <= x < d and 0 <= y < d:
                        lo1, lo2 = min(a, x) - S, min(b, y) - S
                        out.append((a, b, x, y, .5 * np.sqrt((S * (S + 1) - lo1 * (lo1 + 1)) * (S * (S + 1) - lo2 * (lo2 + 1)))))
    else:                                                # -(2S+1) P = -|v><v|, v = sum (-1)^a |a, 2S-a>
        for a in range(d):
            for x in range(d): out.append((a, S2 - a, x, S2 - x, -(-1.) ** (a + x)))
    return out
def basis(d, n, total):
    v = s = np.zeros(1, dtype=np.int64)
    for i in range(n):
        v = (v[:, None] * d + np.arange(d)).ravel(); s = (s[:, None] + np.arange(d)).ravel()
        k = (s <= total) & (s + (n - 1 - i) * (d - 1) >= total); v, s = v[k], s[k]
    return v
def operator(S2, n, st, terms):                          # terms: list of (site i, site j, factor, kind)
    d, N = S2 + 1, len(st); M = sp.csr_matrix((N, N)); dig = [((st // d ** i) % d).astype(np.int8) for i in range(n)]
    for i, j, c, kind in terms:
        R, C, V = [], [], []
        for a, b, x, y, val in two_site(S2, kind):
            k = np.nonzero((dig[i] == a) & (dig[j] == b))[0]
            if len(k) == 0 or val == 0: continue
            R.append(np.searchsorted(st, st[k] + (x - a) * d ** i + (y - b) * d ** j)); C.append(k); V.append(np.full(len(k), c * val))
        M = M + sp.csr_matrix((np.concatenate(V), (np.concatenate(R), np.concatenate(C))), shape=(N, N))
    return M
def hamiltonian(chain, S2, n, st):
    T = [(i, (i + 1) % n, 1., 'proj' if chain == 'Proj' else 'dot') for i in range(n)]
    if chain == 'MG': T += [(i, (i + 2) % n, .5, 'dot') for i in range(n)]
    return operator(S2, n, st, T)
def low(H, k):
    if H.shape[0] < 400: w, v = np.linalg.eigh(H.toarray()); return w[:k], v[:, :k]
    w, v = sla.eigsh(H, k=k, which='SA', tol=1e-11, ncv=24, v0=np.cos(np.arange(H.shape[0]) ** 1.3)); q = np.argsort(w); return w[q], v[:, q]
def shift(S2, n, st):                                    # translation by one site
    d = S2 + 1; return np.searchsorted(st, (st % d ** (n - 1)) * d + st // d ** (n - 1))
def lanczos(o, psi, m):
    Q, al, be = [psi], [], []
    for i in range(m):
        w = o @ Q[-1]; al.append(w @ Q[-1])
        for _ in range(2):
            for q in Q: w = w - (q @ w) * q
        b = np.linalg.norm(w)
        if b < 1e-10 or i == m - 1: break
        be.append(b); Q.append(w / b)
    t, U = np.linalg.eigh(np.diag(al) + np.diag(be, 1) + np.diag(be, -1)); return Q, t, U
rows = [('Heis', 1, 8), ('Heis', 1, 12), ('Heis', 1, 16), ('Heis', 3, 6), ('Heis', 3, 8),
        ('MG', 1, 8), ('MG', 1, 12), ('MG', 1, 16), ('Proj', 4, 4), ('Proj', 4, 6), ('Proj', 4, 8)]
bad = 0; old = {}
for chain, S2, n in rows:
    st = basis(S2 + 1, n, S2 * n // 2); H = hamiltonian(chain, S2, n, st); e, v = low(H, 3); psi = v[:, 0]
    st1 = basis(S2 + 1, n, S2 * n // 2 + 1); e1 = low(hamiltonian(chain, S2, n, st1), 1)[0][0]
    gap = min(e[1], e1) - e[0]
    if chain == 'MG':                                    # two ground states: take a combination that translation maps to a multiple of itself
        t = shift(S2, n, st); W = v[:, :2]; A = np.array([[W[:, i] @ W[t, j] for j in range(2)] for i in range(2)])
        q, X = np.linalg.eigh((A + A.T) / 2); psi = W @ X[:, 1]; psi /= np.linalg.norm(psi)
    o = operator(S2, n, st, [(i, (i + 1) % n, (-1.) ** i / n, 'dot') for i in range(n)])
    x = o @ psi; y = o @ x; m2 = x @ x; ratio = (y @ y) / m2 ** 2
    Q, t, U = lanczos(o, psi, 60); c = U @ (np.sin(np.pi * np.clip(t / np.sqrt(m2), -.5, .5)) * U[0]); g = sum(ci * q for ci, q in zip(c, Q))
    mean = psi @ g; g = g - mean * psi; cost = (g @ (H @ g)) / (g @ g) - e[0]
    if cost < gap - 1e-7 or abs(psi @ x) > 1e-8: bad += 1; print('BAD', chain, S2, n)
    if chain == 'Heis' and not (n * gap >= 2 and n * cost >= 2): bad += 1; print('BAD', chain, S2, n)
    if (chain, S2) == ('Heis', 1) and not ratio > old.get((chain, S2), 0): bad += 1; print('BAD ratio', chain, S2, n)
    if chain == 'MG' and not (gap < 1e-8 and n * cost < .5 and ratio < old.get((chain, S2), 9)): bad += 1; print('BAD: the control should have two values and no splitting')
    old[chain, S2] = ratio
    print('%-4s S=%.1f n=%2d dim=%6d  n*(E1-E0)=%8.4f  rms=%.5f  ratio=%.4f  n*cost=%8.4f' % (chain, S2 / 2, n, len(st), n * gap + 0., np.sqrt(m2), ratio, n * cost), flush=True); memory()
print('largest memory %.0f MB' % memory()); print('RESULT ring_laws:', 'ALL OK' if not bad else 'FAILED'); sys.exit(1 if bad else 0)
