"""Higher orders in kappa on a short chain (Theorem 2.3 and Table 2).

One species on W columns x1 = 0..W-1, infinite time, Coulomb energy of the three-dimensional lattice, photons taken
as INSTANTANEOUS (a simplification: the paper has the full propagator).  The transfer matrix then gives the exact
coefficients A(n,2d) of e^(2n) kappa^(2d) of the logarithm of its largest eigenvalue.
Compared: the growth rate in n with R_d, the largest value of (Coulomb energy)/(M * lines) over the slices that can
be made with d steps, and the sign of (-1)^n A(n,2d), which must be + where R_d jumps.  Floating point."""
import numpy as np

def coulomb(N, m):
    k = 2 - 2 * np.cos(2 * np.pi * np.arange(N) / N)
    L = k[:, None, None] + k[None, :, None] + k[None, None, :]; L[0, 0, 0] = 1; g = 1 / L; g[0, 0, 0] = 0
    return np.fft.irfftn(g[:, :, :N // 2 + 1], s=(N,) * 3, axes=(0, 1, 2))[:m, 0, 0]

def layer(below, above, W):
    """number of ways, by number of horizontal steps, to pass from the lines below to the lines above in one time layer"""
    need = []
    for x in range(W):
        a, b, up = below >> x & 1, above >> x & 1, x % 2 == 0
        need.append("closed" if a and b else "leave" if (a and up) or (b and not up) else "enter" if a or b else "free")
    state = {(0, 0): {0: 1}}                                     # (step right, step left) on the bond left of x
    for x in range(W):
        new = {}
        for (r, l), poly in state.items():
            for r2 in (0, 1):
                for l2 in (0, 1):
                    if x == W - 1 and r2 + l2: continue
                    i, o = r + l2, l + r2
                    good = {"closed": (i, o) == (0, 0), "leave": (i, o) == (0, 1), "enter": (i, o) == (1, 0), "free": i == o <= 1}[need[x]]
                    if good:
                        t = new.setdefault((r2, l2), {})
                        for h, c in poly.items(): t[h + r2 + l2] = t.get(h + r2 + l2, 0) + c
        state = new
    return state.get((0, 0), {})

def run(W, kt, dmax, nmax):
    V = coulomb(64, W); M = -np.log(kt); sg = [1 if x % 2 == 0 else -1 for x in range(W)]
    S = [s for s in range(1 << W) if sum(sg[x] for x in range(W) if s >> x & 1) == 0]; n = len(S)
    occ = [[x for x in range(W) if s >> x & 1] for s in S]
    q = [.5 * sum(sg[x] * sg[y] * V[abs(x - y)] for x in o for y in o) for o in occ]
    links = {}
    for A in range(n):
        for B in range(n):
            for h, c in layer(S[A], S[B], W).items(): links.setdefault(h, []).append((A, B, c))
    dist = [0] + [10 ** 6] * (n - 1)
    for _ in range(2 * W):
        for h, L in links.items():
            for A, B, c in L: dist[B] = min(dist[B], dist[A] + h)
    R = [0] + [max(q[i] / (M * len(occ[i])) for i in range(1, n) if dist[i] <= d) for d in range(1, dmax + 1)]
    unit = 1 / R[dmax]                                           # e^2 is measured in this unit, to avoid overflow
    mul = lambda a, b: np.convolve(a, b)[:nmax + 1]
    def boltz(i):
        a = np.zeros(nmax + 1); a[0] = np.exp(-M * len(occ[i]))
        for m in range(1, nmax + 1): a[m] = -a[m - 1] * q[i] * unit / m
        return a
    def inverse(a):
        r = np.zeros(nmax + 1); r[0] = 1 / a[0]
        for m in range(1, nmax + 1): r[m] = -np.dot(a[1:m + 1], r[m - 1::-1][:m]) / a[0]
        return r
    one = np.zeros(nmax + 1); one[0] = 1; E = [boltz(i) for i in range(n)]; res = [None] + [inverse(one - E[i]) for i in range(1, n)]
    K = 2 * dmax; vec = [[np.zeros(nmax + 1) for _ in range(K + 1)] for _ in range(n)]; vec[0][0] = one
    lam = [one] + [None] * K                                     # eigenvalue as a series in kappa
    for k in range(1, K + 1):
        rhs = [np.zeros(nmax + 1) for _ in range(n)]
        for h, L in links.items():
            if 0 < h <= k:
                for A, B, c in L: rhs[A] = rhs[A] + c * mul(E[B], vec[B][k - h])
        lam[k] = rhs[0]
        for A in range(1, n):
            s = rhs[A].copy()
            for m in range(1, k): s -= mul(lam[m], vec[A][k - m])
            vec[A][k] = mul(res[A], s)
    log = [np.zeros(nmax + 1) for _ in range(K + 1)]
    for k in range(1, K + 1): log[k] = (k * lam[k] - sum(m * mul(log[m], lam[k - m]) for m in range(1, k))) / k
    good = True
    for d in range(1, dmax + 1):
        a = log[2 * d]; signs = set((np.sign(a[nmax - 10:]) * (-1.0) ** np.arange(nmax - 10, nmax + 1)).astype(int)); jump = R[d] > R[d - 1] * (1 + 1e-9)
        ratio = -a[nmax] / a[nmax - 1] / unit
        if jump: good &= signs == {1} and abs(ratio / R[d] - 1) < .02
        print("  W=%d kappa_t=%.2f order kappa^%-2d  growth rate at n=%d: %.5f   R_d = %.5f   jump: %-3s  sign of (-1)^n A: %s" % (W, kt, 2 * d, nmax, ratio, R[d], "yes" if jump else "no", "/".join("%+d" % s for s in signs)))
    return good
ok = run(4, .3, 4, 300) & run(6, .3, 6, 300) & run(6, .05, 6, 300)
print("RESULT orders", "passed" if ok else "FAILED")
