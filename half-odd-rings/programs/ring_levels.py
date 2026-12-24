# Heisenberg rings, program one: sparse matrices in the sectors M = 0 and M = 1.
# Checks for spin S and even n: the second level of M = 0 is not below the lowest level of M = 1 (Proposition 2.5, m = 0),
# and n (E_1 - E_0) >= 2 (Theorem 1.1).   Floating point; a test, not a proof.
import numpy as np, resource
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh
def levels(S2, n, M, nev=3):
    d = S2 + 1; S = S2 / 2; m = np.arange(d) - S; up = np.sqrt(np.maximum(S * (S + 1) - m * (m + 1), 0))
    target = int(round(M + n * S)); codes = np.zeros(1, np.int64); tot = np.zeros(1, np.int64)
    for j in range(n):                                             # all occupations with the right sum
        codes = (codes[:, None] + np.arange(d) * d**j).ravel(); tot = (tot[:, None] + np.arange(d)).ravel()
        keep = (tot <= target) & (tot + (n - 1 - j) * (d - 1) >= target); codes = codes[keep]; tot = tot[keep]
    codes.sort(); N = len(codes); dig = np.array([(codes // d**j) % d for j in range(n)], dtype=np.int8)
    diag = np.zeros(N); R = []; C = []; A = []
    for j in range(n):
        q = (j + 1) % n; a = dig[j].astype(int); b = dig[q].astype(int); diag += m[a] * m[b]
        ok = np.nonzero((a < d - 1) & (b > 0))[0]
        R.append(np.searchsorted(codes, codes[ok] + d**j - d**q)); C.append(ok); A.append(0.5 * up[a[ok]] * up[b[ok] - 1])
    H = sp.csr_matrix((np.concatenate(A), (np.concatenate(R), np.concatenate(C))), shape=(N, N)); H = H + H.T + sp.diags(diag)
    if N < 400: return N, np.sort(np.linalg.eigvalsh(H.toarray()))[:nev]
    return N, np.sort(eigsh(H, k=nev, which='SA', tol=1e-11)[0])
bad = 0; count = 0
for S2, ns in ((1, (4, 6, 8, 10, 12, 14)), (2, (4, 6, 8)), (3, (4, 6, 8)), (4, (4, 6)), (5, (4, 6)), (7, (4,))):
    for n in ns:
        N0, e0 = levels(S2, n, 0); N1, e1 = levels(S2, n, 1, 2)
        g = e1[0] - e0[0]; order = e0[1] - e1[0]; ok = order > -1e-8 and n * g >= 2 - 1e-8; bad += not ok; count += 1
        print("Heis S=%g n=%d states=%d  n*(e1-E0)=%.4f  n*(e02-E0)=%.4f  %s" % (S2 / 2, n, N0, n * g, n * (e0[1] - e0[0]), "ok" if ok else "BAD"), flush=True)
print("memory %.0f MB" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1e6 if __import__('sys').platform == 'darwin' else 1e3)))
print("RESULT ring_levels: %d rings, %s" % (count, "ALL OK" if not bad else "%d BAD" % bad))
raise SystemExit(bad > 0)
