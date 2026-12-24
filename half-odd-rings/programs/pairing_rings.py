# Chains of singlet projections H = -(2S+1) sum P_{j,j+1} on even rings, in the space of the non-crossing pairings of n points on a circle.
# Rules for a pairing state and the bond (i,j): if i and j are paired, -(2S+1) times the same state; if not, minus the state with i-j and the two old partners paired.
# Prints n times the distance of the two lowest levels in this space (Table 1).   Floating point; a test, not a proof.
import numpy as np, scipy.sparse as sp, resource, sys
from scipy.sparse.linalg import eigs
from functools import lru_cache
@lru_cache(None)
def pairings(l):
    if l == 0: return ((),)
    return tuple(((0, k),) + tuple((a + 1, b + 1) for a, b in x) + tuple((a + k + 1, b + k + 1) for a, b in y)
                 for k in range(1, l, 2) for x in pairings(k - 1) for y in pairings(l - k - 1))
small = {}
for N in (3, 4, 5, 6):
    for n in (4, 6, 8, 10, 12, 14, 16, 18):
        states = []
        for m in pairings(n):
            p = [0] * n
            for a, b in m: p[a] = b; p[b] = a
            states.append(tuple(p))
        ix = {p: i for i, p in enumerate(states)}; R = []; C = []; V = []
        for c, p in enumerate(states):
            for i in range(n):
                j = (i + 1) % n
                if p[i] == j: R.append(c); C.append(c); V.append(-float(N))
                else:
                    q = list(p); a, b = p[i], p[j]; q[a] = b; q[b] = a; q[i] = j; q[j] = i; R.append(ix[tuple(q)]); C.append(c); V.append(-1.)
        H = sp.csr_matrix((V, (R, C)), shape=(len(states),) * 2)
        e = np.sort(np.linalg.eigvals(H.toarray()).real) if len(states) < 200 else np.sort(eigs(H, k=4, which='SR', tol=1e-11)[0].real)
        print("Pair S=%g n=%d states=%d  n*(second-lowest)=%.6f" % ((N - 1) / 2, n, len(states), n * (e[1] - e[0])), flush=True)
    small[N] = n * (e[1] - e[0])
print("memory %.0f MB" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1e6 if sys.platform == 'darwin' else 1e3)))
ok = small[5] < 2 and small[6] < 2
print("control: for S=2 and S=5/2 the bound 2/n is violated at n=18:", "ok" if ok else "BAD")
print("RESULT pairing_rings:", "DONE" if ok else "BAD"); raise SystemExit(not ok)
