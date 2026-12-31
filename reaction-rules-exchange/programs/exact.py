"""Exact rational arithmetic (fractions, no floating point in any decision). Ring of 4, 4 electrons, total spin 0: the number of levels below a rational e is the number of negative pivots of
Z^T (H - e) Z, Z = integer basis of the 20 singlets (null space of S+), by Sylvester's law.   usage: exact.py"""
from fractions import Fraction as F
import numpy as np
from ring import *
R = Ring(4, 2, 0); I = lambda M: [[int(x) for x in r] for r in np.rint(M.toarray())]; h = [I(a[0] + a[1] + a[2]) for a in R.h]; P = [I(p) for p in R.P]; E = [[int(x) for x in e] for e in R.pairs]; dd = [sum(1 for x in o if x == 2) for o in R.occ]; sg = I(R.splus())
def nullspace(S):
    A = [[F(x) for x in r] for r in S]; n = len(A[0]); piv, r = [], 0
    for c_ in range(n):
        k = next((i for i in range(r, len(A)) if A[i][c_]), None)
        if k is None: continue
        A[r], A[k] = A[k], A[r]; A[r] = [x / A[r][c_] for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c_]: f = A[i][c_]; A[i] = [a - f * b for a, b in zip(A[i], A[r])]
        piv.append(c_); r += 1
        if r == len(A): break
    out = []
    for c_ in range(n):
        if c_ not in piv: v = [F(0)] * n; v[c_] = F(1); [v.__setitem__(p, -A[i][c_]) for i, p in enumerate(piv)]; out.append(v)
    assert all(sum(a * b for a, b in zip(row, v)) == 0 for row in S for v in out); return out
Z = nullspace(sg); assert len(Z) == 20
def below(ring, t, U_, K, e):
    "exact number of singlet levels below e; ring = +1 Hueckel, -1 Moebius (allowed for 4 electrons)"
    s = [1, 1, 1, 1 if ring == R.allowed else -1]; n = R.dim
    H = [[-sum(s[j] * t[j] * h[j][x][y] for j in range(4)) + sum(K[j] * P[j][x][y] for j in range(4)) + ((U_ * dd[x] - sum(K[j] * E[j][x] for j in range(4)) - e) if x == y else 0) for y in range(n)] for x in range(n)]
    HZ = [[sum(H[x][y] * z[y] for y in range(n) if z[y] and H[x][y]) for x in range(n)] for z in Z]; M = [[sum((a * b for a, b in zip(z, w) if a and b), F(0)) for w in HZ] for z in Z]; k = 0
    for i in range(20):
        assert M[i][i] != 0; k += M[i][i] < 0
        for j in range(i + 1, 20):
            f = M[j][i] / M[i][i]
            if f: M[j] = [a - f * b for a, b in zip(M[j], M[i])]
    return k
one = [F(1)] * 4
def exchange(K, e1, e2): a, b = below(1, one, F(8), [K] * 4, e1), below(-1, one, F(8), [K] * 4, e2); print("K = %s, U = 8, t = 1: singlets below %s Hueckel %d, below %s Moebius %d" % (K, e1, a, e2, b)); return a >= 1 and b == 0
print("large K breaks the ordering:", "PROVED: E(Hueckel) < -1.06, E(Moebius) > -1.05" if exchange(F(3, 10), F(-106, 100), F(-105, 100)) else "FAIL")
print("CONTROL same statement for K = 0:", "ACCEPTED" if exchange(F(0), F(-106, 100), F(-105, 100)) else "refused")
def light(s, U_, e): t = [(1 - s) * F(11, 10), (1 - s) * F(8, 10) + s * F(11, 10), (1 - s) * F(11, 10), 2 * s]; a, b = below(-1, t, U_, [F(0)] * 4, e), below(1, t, U_, [F(0)] * 4, e); print("butadiene path, Hubbard, s = %s, U = %s: singlets below %s: Moebius %d, Hueckel %d" % (s, U_, e, a, b)); return a >= 2 and b <= 1
for U_, e in ((F(4), F(-56, 117)), (F(2), F(-95, 107))): print("first excited singlet lower on the thermally allowed ring:", "PROVED" if light(F(1, 10), U_, e) else "FAIL")
print("CONTROL same statement at s = 1/5, U = 4:", "ACCEPTED" if light(F(1, 5), F(4), F(-104, 193)) else "refused"); print("peak %.0f MB" % peak()); print("RESULT ok")
