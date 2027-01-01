# Many-electron matrices without bit strings: everything on N electrons is made from N x N minors.
#   G(A,N): the matrix of all N x N minors of A = the action of A on N electrons
#   d(A,N): c*Ac on N electrons = coefficient of x in G(1 + x A, N), read off with N+1 roots of unity
import numpy as np, itertools, math, resource, sys
def subsets(n, N): return np.array(list(itertools.combinations(range(n), N)), dtype=int).reshape(math.comb(n, N), N)
def G(A, N):
    n = len(A); S = subsets(n, N); D = len(S)
    if N == 0: return np.ones((1, 1), complex)
    out = np.empty((D, D), complex)
    for i, I in enumerate(S): out[i] = np.linalg.det(A[I][:, S].transpose(1, 0, 2))
    return out
def d(A, N):
    if N == 0: return np.zeros((1, 1), complex)          # no electron, no energy
    n = len(A); w = np.exp(2j * np.pi * np.arange(N + 1) / (N + 1))
    return sum(np.conj(z) * G(np.eye(n) + z * A, N) for z in w) / (N + 1)
def create(v, N, n):
    """c*(v) from N to N+1 electrons, v a column of length n."""
    S, T = subsets(n, N), subsets(n, N + 1); ix = {tuple(t): k for k, t in enumerate(T)}; M = np.zeros((len(T), len(S)), complex)
    for k, s in enumerate(S):
        for a in range(n):
            if v[a] != 0 and a not in s:
                t = tuple(sorted((*s, a))); M[ix[t], k] += v[a] * (-1) ** t.index(a)
    return M
def pair_creator(w, N):
    """D* = (1/2) sum_j c*(e_j) c*(U e_j) from N to N+2 electrons, U = w K, so U e_j = column j of w."""
    n = len(w); e = np.eye(n)
    return sum(create(e[:, j], N + 1, n) @ create(w[:, j], N, n) for j in range(n)) / 2
def peak():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1e6 if sys.platform == 'darwin' else 1e3)
    if m > 280: sys.exit('stopped: more than 280 MB')
    return 'peak %.0f MB' % m
