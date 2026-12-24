# Heisenberg chain against the chain of singlet projections, in the space of the spins (Table 2 and Proposition 6.1).
# n (e1 - E0): lowest level with M = 1.  n (e02 - E0): second level with M = 0.  Delta_1: largest normalised determinant for one bond at time 1.
# Built from two-site matrices; shares nothing with the other programs.   Floating point; a test, not a proof.
import numpy as np, scipy.sparse as sp, resource, sys, itertools
from scipy.sparse.linalg import eigsh
from math import comb
bad = []
def check(name, ok):
    print("  " + name, "ok" if ok else "BAD", flush=True)
    if not ok: bad.append(name)
def heis(d):
    S = (d - 1) / 2; m = np.arange(d) - S; z = np.diag(m); p = np.zeros((d, d))
    for a in range(d - 1): p[a + 1, a] = np.sqrt(S * (S + 1) - m[a] * (m[a] + 1))
    return np.kron(z, z) + .5 * (np.kron(p, p.T) + np.kron(p.T, p))
def proj(d):
    v = np.zeros(d * d)
    for a in range(d): v[a + d * (d - 1 - a)] = (-1)**a
    return -np.outer(v, v)
def low(d, n, M, h, k):
    t = M + n * (d - 1) // 2; c = np.zeros(1, np.int64); q = np.zeros(1, np.int64)
    for j in range(n):
        c = (c[:, None] + np.arange(d) * d**j).ravel(); q = (q[:, None] + np.arange(d)).ravel()
        keep = (q <= t) & (q + (n - 1 - j) * (d - 1) >= t); c = c[keep]; q = q[keep]
    c = np.sort(c); N = len(c); H = sp.csr_matrix((N, N))
    for i in range(n):
        j = (i + 1) % n; a = (c // d**i) % d; b = (c // d**j) % d; col = a + d * b; R = []; C = []; V = []
        for r, s in zip(*np.nonzero(h)):
            x = np.nonzero(col == s)[0]; new = c[x] + (r % d - a[x]) * d**i + (r // d - b[x]) * d**j
            R.append(np.searchsorted(c, new)); C.append(x); V.append(np.full(len(x), h[r, s]))
        H = H + sp.csr_matrix((np.concatenate(V), (np.concatenate(R), np.concatenate(C))), shape=(N, N))
    if N < 700: return np.linalg.eigvalsh(H.toarray())[:k]
    return np.sort(eigsh(H, k=k, which='SA', tol=1e-11, ncv=40)[0])
def kernel(d, h, t):                                              # e^{-th} with changed signs, as a function of two sets of strands
    s = d - 1; sg = np.array([(-1)**(i % d) for i in range(d * d)]); e, v = np.linalg.eigh(h)
    K = (v * np.exp(-t * e)) @ v.T * sg[:, None] * sg[None, :]
    W = lambda A: (sum(1 for q in A if q < s), sum(1 for q in A if q >= s))
    def D(A, B):
        p, q = W(A), W(B); return K[p[0] + d * p[1], q[0] + d * q[1]] / np.sqrt(comb(s, p[0]) * comb(s, p[1]) * comb(s, q[0]) * comb(s, q[1]))
    return D
def pqw(D, I, i, j): return D(I, I) * D(I | {i, j}, I | {i, j}), D(I | {i}, I | {i}) * D(I | {j}, I | {j}), D(I | {i}, I | {j})**2
def delta(d, h, t):
    s = d - 1; D = kernel(d, h, t); m = -9
    for x in range(s + 1):
        for y in range(s + 1):
            I = set(range(x)) | set(range(s, s + y))
            for i, j in itertools.combinations([q for q in range(2 * s) if q not in I], 2):
                p, q, w = pqw(D, I, i, j); m = max(m, ((p - q - w)**2 - 4 * q * w) / (p + q + w)**2)
    return m
for name, f in (("Heis", heis), ("Proj", proj)):
    for d, ns in ((2, (6, 8, 10)), (3, (4, 6, 8)), (4, (4, 6)), (5, (4, 6)), (6, (4, 6))):
        h = f(d); dl = delta(d, h, 1.0)
        for n in ns:
            e0 = low(d, n, 0, h, 2); e1 = low(d, n, 1, h, 2)[0]; t, s = n * (e1 - e0[0]), n * (e0[1] - e0[0])
            print("%s S=%g n=%d  n*(e1-E0)=%.6f  n*(e02-E0)=%.6f  Delta_1=%.6f" % (name, (d - 1) / 2, n, t, s, dl), flush=True)
            if name == "Heis": check("order and 2/n", s >= t - 1e-7 and t >= 2 - 1e-7)
        if name == "Heis": check("Delta_1 <= 0", dl <= 1e-10)
        elif d >= 3: check("control: order violated on the longest ring and Delta_1 > 0", s < t - 1e-3 and dl > 1e-3)
for d in (3, 4, 5, 6):                                            # the pair used in the proof of Proposition 6.1
    S = (d - 1) / 2; s = d - 1
    for t in (.1, 1.0):
        kap = (np.exp(d * t) - 1) / d; p, q, w = pqw(kernel(d, proj(d), t), set(range(s)), s, s + 1)
        check("Proposition 6.1, S=%g t=%g: p=%.6f" % (S, t, p), abs(p / ((1 + kap) / (S * (2 * S - 1))) - 1) < 1e-9 and abs(q * 4 * S * S - 1) < 1e-9 and abs(w * 4 * S * S - 1) < 1e-9
              and (((p - q - w)**2 - 4 * q * w > 0) == (kap > 1 - 1 / S)))
print("memory %.0f MB" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1e6 if sys.platform == 'darwin' else 1e3)))
print("RESULT level_order:", "ALL OK" if not bad else "BAD %s" % bad); raise SystemExit(len(bad) > 0)
