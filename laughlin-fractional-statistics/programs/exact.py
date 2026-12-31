"""usage: exact.py . Exact rational values of c_k/c_0, k = 0..N, for few particles: Z_N(a,0) = sum_k c_k |a|^(2k).
Way A expands prod(z_i-z_j)^m prod z_i e_(N-k) in monomials, with int |z|^(2l) exp(-|z|^2) = pi l!. Way B (m = 1) uses the determinant formula for two holes. Damaged data must be refused."""
import sys, itertools, resource
from fractions import Fraction as F
from math import factorial as f
def wayA(N, m, damage=False):
    P = {(1,)*N: 1}
    for i, j in [(i, j) for i in range(N) for j in range(i+1, N)]*m:
        Q = {}
        for e, v in P.items():
            for l, s in ((i, 1), (j, -1)):
                a = list(e); a[l] += 1; a = tuple(a); Q[a] = Q.get(a, 0)+s*v
        P = {e: v for e, v in Q.items() if v}
    if damage: e = max(P, key=lambda e: abs(P[e])); P[e] += 1
    c = []
    for k in range(N+1):
        Q = {}
        for S in itertools.combinations(range(N), N-k):
            for e, v in P.items():
                a = tuple(x+(i in S) for i, x in enumerate(e)); Q[a] = Q.get(a, 0)+v
        t = 0
        for e, v in Q.items():
            w = v*v
            for x in e: w *= f(x)
            t += w
        c.append(t)
    return [F(x, c[0]) for x in c]
def wayB(N):       # m = 1: Z(a,0) ~ (K(a,a)K(0,0)-|K(a,0)|^2)/|a|^2 = sum_{l=1}^{N+1} |a|^(2l-2)/l!
    return [F(1, f(k+1)) for k in range(N+1)]
bad = 0
for N in (3, 4, 5):
    A, B, D = wayA(N, 1), wayB(N), wayA(N, 1, True); print("m 1 N %d way A = way B: %s" % (N, A == B)); bad += A != B
    print("CONTROL m 1 N %d damaged expansion = way B: %s" % (N, D == B)); bad += D == B
for N, m in ((4, 1), (4, 2), (4, 3), (5, 2)):
    c = wayA(N, m); print("DATA %d %d %s" % (N, m, " ".join("%.15e" % float(x) for x in c)))
print("peak memory %.0f MB" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform == 'darwin' else 2**10))); print("RESULT ok" if not bad else "RESULT FAILED"); sys.exit(int(bad > 0))
