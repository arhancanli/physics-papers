"""Test in double precision (not part of the proof) of the inequalities in sections 3 and 4 on small tori by exact diagonalisation."""
import itertools, numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigsh
def torus(Ls): 
    S = list(itertools.product(*map(range, Ls))); ix = {s: i for i, s in enumerate(S)}
    return S, [(ix[s], ix[tuple((s[j] + (j == a)) % Ls[j] for j in range(len(Ls)))], a) for s in S for a in range(len(Ls))]
def ground(Ls, N, D):                  # h = -sum (b*b' + h.c.) + 2D sum S3 S3
    S, B = torus(Ls); V = len(S); st = [sum(1 << i for i in c) for c in itertools.combinations(range(V), N)]; p = {s: i for i, s in enumerate(st)}; r, c, d = [], [], []
    for s in st:
        z = 0.
        for x, y, _ in B:
            u, v = s >> x & 1, s >> y & 1; z += 2 * D * (u - .5) * (v - .5)
            if u != v: r.append(p[s ^ (1 << x) ^ (1 << y)]); c.append(p[s]); d.append(-1.)
        r.append(p[s]); c.append(p[s]); d.append(z)
    H = csr_matrix((d, (r, c)), shape=(len(st),) * 2)
    if len(st) < 400: e, v = np.linalg.eigh(H.toarray())
    else: e, v = eigsh(H, k=1, which="SA", tol=1e-12)
    v = abs(v[:, 0]); G = np.zeros((V, V)); Z = np.zeros((V, V)); n = np.array([[s >> x & 1 for x in range(V)] for s in st])
    Z = np.einsum("s,sx,sy->xy", v * v, n - .5, n - .5)
    for x in range(V):
        for y in range(V):
            G[x, y] = (v * v * n[:, x]).sum() if x == y else sum(v[k] * v[p[s ^ (1 << x) ^ (1 << y)]] for k, s in enumerate(st) if s >> y & 1 and not s >> x & 1)
    return e[0], G, Z, S, B
print("half filling: E(sector) minimal at N=V/2, |rho3|<=rho, g_p^2 <= c_p/(4 eps_p)")
for Ls, D in (((4, 4), 0.), ((4, 4), .1), ((4, 4), .9)):
    V = int(np.prod(Ls)); E = [ground(Ls, N, D)[0] for N in range(5, 9)] if D == .1 else None
    if E: print("  E_N, N=5..8:", np.round(E, 4)); assert E[3] == min(E)
    e, G, Z, S, B = ground(Ls, V // 2, D); r = np.mean([G[x, y] for x, y, _ in B]) / 2; r3 = np.mean([Z[x, y] for x, y, _ in B]); worst = 0
    for q in itertools.product(*[range(l) for l in Ls]):
        if any(q):
            k = 2 * np.pi * np.array(q) / np.array(Ls); ph = np.exp(1j * np.array(S) @ k); g = (ph.conj() @ G @ ph).real / V / 2; ga = np.cos(k).mean(); d = len(Ls)
            worst = max(worst, g * g / (2 * d * (r - D * r3 - ga * (r3 - D * r)) / (8 * d * (1 - ga))))
    print("  %s D=%.1f: rho=%.4f rho3=%.4f, max over p of g_p^2 4 eps_p/c_p = %.4f, m2=%.4f" % (Ls, D, r, r3, worst, G.sum() / V ** 2)); assert abs(r3) <= r and worst <= 1
print("folded inequality (4.3) and convexity")
for Ls in ((5, 5), (3, 3, 3)):
    V, d = int(np.prod(Ls)), len(Ls); E = {0: 0.}
    for N in (1, 2, 3, 4): E[N], G, Z, S, B = ground(Ls, N, 0.)
    assert all(E[n + 1] + E[n - 1] > 2 * E[n] for n in (1, 2, 3)); E, G, Z, S, B = ground(Ls, 3, 0.)
    mu = E / 3; dl = 1 - 6 / V; bG = np.mean([G[x, y] for x, y, _ in B]); ze = 4 * np.mean([Z[x, y] for x, y, _ in B]); tot = 0
    for q in itertools.product(*[range(l) for l in Ls]):
        k = 2 * np.pi * np.array(q) / np.array(Ls); ph = np.exp(1j * np.array(S) @ k); a = (ph.conj() @ G @ ph).real / V; M = 4 * d * bG - 2 * d * np.cos(k).mean() * ze - mu * dl
        if any(q): tot += (np.sin(k) ** 2).sum() * a * a * (a + dl) / M
    print("  %s N=3: left side / right side of (4.3) = %.4f, depletion %.4f" % (Ls, tot / (d * bG * V / 4), 1 - G.sum() / V / 3)); assert tot <= d * bG * V / 4
print("RESULT SMALL TORI OK")
