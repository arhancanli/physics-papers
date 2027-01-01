"""A certificate of the form used in Theorem 2.3, for the smallest cube (side 2, eight sites), in exact rational arithmetic.
Statement: every translation invariant state of the infinite cubic lattice with energy density <= u has T(2) >= s.
Certificate: T_b - s + beta (h_b - u) >= 0 as a 256 x 256 matrix, h_b = mean of the energy over the cube (the translation terms X_j are implicit in this mean).
This shows the format only.  A cube of side 2 says nothing about long-range order."""
import itertools, sys
from fractions import Fraction as F
import numpy as np
S = list(itertools.product((0, 1), repeat=3)); B = [(i, j) for i in range(8) for j in range(i) if sum(abs(a - b) for a, b in zip(S[i], S[j])) == 1]
def block(N, D, mu, s, beta, u):
    st = [c for c in range(256) if bin(c).count("1") == N]; ix = {c: i for i, c in enumerate(st)}; M = [[F(0)] * len(st) for _ in st]
    for c in st:
        o = [(c >> x) & 1 for x in range(8)]; i = ix[c]
        # T_b = <R_b^2 + Y_b^2>: 2 on a site, 2(S+S- + h.c.) on an ordered pair, divided by 64;  h_b: 3 bonds per site, 12 bonds in the cube
        M[i][i] += F(16, 64) - s + beta * (sum(D * F(2 * o[x] - 1, 2) * (2 * o[y] - 1) for x, y in B) * F(3, 12) - mu * F(N, 8) - u)
        for x in range(8):
            for y in range(x):
                if o[x] != o[y]: M[i][ix[c ^ (1 << x) ^ (1 << y)]] += F(4, 64) - beta * F(3, 12) * ((x, y) in B)
    return M
def positive(M):
    """exact proof that M >= 0: M = P + E with P = K K^T / 2^52, K an integer matrix (rounded Cholesky factor of M - 2^-10), and E diagonally dominant"""
    try: K = np.rint(np.linalg.cholesky(np.array(M, dtype=float) - 2.0**-10 * np.eye(len(M))) * 2**26).astype(np.int64)
    except np.linalg.LinAlgError: return False
    P = K @ K.T                                  # exact: all sums stay below 2^63
    assert int(np.abs(K).max())**2 * len(M) < 2**62
    for i, row in enumerate(M):
        E = [x - F(int(q), 2**52) for x, q in zip(row, P[i])]
        if E[i] < sum(abs(e) for j, e in enumerate(E) if j != i): return False
    return True
def best(D, mu, u):
    """floating point search for beta"""
    def low(b): return min(np.linalg.eigvalsh(np.array(block(N, D, mu, F(0), F(b).limit_denominator(1000), u), dtype=float))[0] for N in range(9))
    grid = [k / 10 for k in range(0, 31)]; b = max(grid, key=low); return F(b).limit_denominator(1000), low(b)
ok = True
for name, D, mu, u in (("V = 0, mu = 0 (density 1/2)", F(0), F(0), F(-3, 2)), ("V = 2t, mu = -6 (classical density 1/4)", F(1), F(-6), F(3, 4))):
    beta, v = best(D, mu, u); s = F(int(v * 100) - 1, 100); good = all(positive(block(N, D, mu, s, beta, u)) for N in range(9)); bad = all(positive(block(N, D, mu, s + F(1, 20), beta, u)) for N in range(9))
    print(f"{name}: energy density <= {u} implies T(2) >= {s} (T(1) = 2 always); beta = {beta}; exact check {good}; control with s + 1/20 accepted: {bad}"); ok &= good and not bad and s > 0
print("RESULT", "PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
