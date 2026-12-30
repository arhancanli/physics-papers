"""Program 1. Random connected graphs, random hoppings, random V_xy with |V_xy| <= 2 t_xy, random site energies.
Checks, in floating point: the four-number form of Theorem 1 (ground states at fixed N, imaginary time t >= 0, and
grand canonical states at T > 0), and Theorem 2 (gap at fixed N >= half the charge gap).
Controls that MUST fail: V > 2t, V < -2t, fixed N at T > 0.
usage: python3 random_graphs.py [graphs per line, default 60] [seed, default 1]"""
import itertools
import sys
import numpy as np

COUNT = int(sys.argv[1]) if len(sys.argv) > 1 else 60
RNG = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 1)


def random_graph(n):
    pairs = list(itertools.combinations(range(n), 2))
    while True:
        bonds = [pairs[i] for i in RNG.choice(len(pairs), RNG.integers(n - 1, len(pairs) + 1), replace=False)]
        reach, old = {0}, set()
        while reach != old:
            old = set(reach)
            for x, y in bonds:
                if x in reach or y in reach:
                    reach |= {x, y}
        if len(reach) == n:
            return bonds


def sector(n, bonds, t, V, u, N):
    states = [s for s in range(1 << n) if bin(s).count("1") == N]
    index = {s: i for i, s in enumerate(states)}
    H = np.zeros((len(states), len(states)))
    for i, s in enumerate(states):
        H[i, i] = sum(u[x] for x in range(n) if s >> x & 1)
        for (x, y), a, v in zip(bonds, t, V):
            nx, ny = s >> x & 1, s >> y & 1
            H[i, i] += v * nx * ny
            if nx != ny:
                H[index[s ^ (1 << x) ^ (1 << y)], i] -= a
    w, U = np.linalg.eigh(H)
    return states, index, w, U


def lower(n, a, b):
    """matrices of b_x from sector a (N) to sector b (N-1)"""
    M = np.zeros((n, len(b[0]), len(a[0])))
    for i, s in enumerate(a[0]):
        for x in range(n):
            if s >> x & 1:
                M[x, b[1][s ^ (1 << x)], i] = 1
    return M


def margin(P11, rx, ry, g2):
    """sqrt(g2) - |sqrt(P00 P11) - sqrt(P01 P10)|, and the margin of |cov| <= (...)^(1/4) sqrt(g2)"""
    P10, P01 = rx - P11, ry - P11
    P00 = 1 - rx - ry + P11
    c = [max(p, 0.0) for p in (P00, P01, P10, P11)]
    g = np.sqrt(max(g2, 0.0))
    first = g - abs(np.sqrt(c[0] * c[3]) - np.sqrt(c[1] * c[2]))
    second = g * (rx * (1 - rx) * ry * (1 - ry)) ** 0.25 - abs(P11 - rx * ry)
    return min(first, second)


def run(kind, thermal):
    worst = {"ground": 9.0, "time": 9.0, "thermal": 9.0, "fixedN": 9.0, "gap": 9.0}
    for _ in range(COUNT):
        n = int(RNG.integers(2, 7))
        bonds = random_graph(n)
        m = len(bonds)
        t = np.exp(RNG.normal(0, 1.0, m) * RNG.random())
        V = 2 * t * (RNG.uniform(-1, 1, m) if kind == "inside" else np.full(m, kind))
        u = RNG.normal(0, 1, n) * RNG.choice([0, 0.5, 2]) - (0.5 * sum(V) * 2 / n if RNG.random() < 0.5 else 0)
        S = [sector(n, bonds, t, V, u, N) for N in range(n + 1)]
        L = [None] + [lower(n, S[N], S[N - 1]) for N in range(1, n + 1)]
        occ = [np.array([[s >> x & 1 for s in S[N][0]] for x in range(n)], float) for N in range(n + 1)]
        for N in range(1, n):
            E, f = S[N][2], np.abs(S[N][3][:, 0])
            rho = occ[N] @ (f * f)
            worst["gap"] = min(worst["gap"], (E[1] - E[0]) - 0.5 * (S[N + 1][2][0] + S[N - 1][2][0] - 2 * E[0]))
            low, high = L[N] @ f, np.array([L[N + 1][x].T @ f for x in range(n)])
            for tau in (0.0, 0.4, 2.0):
                def decay(vec, sec):
                    c = vec @ sec[3]
                    return (c * np.exp(-tau * (sec[2] - E[0]))) @ c.T
                gm, gp, d = decay(low, S[N - 1]), decay(high, S[N + 1]), decay(occ[N] * f, S[N])
                for x in range(n):
                    for y in range(n):
                        if tau == 0 and x == y:
                            continue
                        key = "ground" if tau == 0 else "time"
                        worst[key] = min(worst[key], margin(d[x, y], rho[x], rho[y], gm[x, y] * gp[x, y]))
        if thermal:
            for beta in (0.3, 1.0, 4.0):
                e0 = min(s[2][0] for s in S)
                R = [(s[3] * np.exp(-beta * (s[2] - e0))) @ s[3].T for s in S]
                Z = sum(np.trace(r) for r in R)
                rho = sum(occ[N] @ np.diag(R[N]) for N in range(n + 1)) / Z
                nn = sum((occ[N] * np.diag(R[N])) @ occ[N].T for N in range(n + 1)) / Z
                G = sum(np.einsum("xai,ij,yaj->xy", L[N], R[N], L[N]) for N in range(1, n + 1)) / Z
                for x, y in itertools.permutations(range(n), 2):
                    worst["thermal"] = min(worst["thermal"], margin(nn[x, y], rho[x], rho[y], G[x, y] ** 2))
                for N in range(1, n):
                    z = np.trace(R[N])
                    r = occ[N] @ np.diag(R[N]) / z
                    q = (occ[N] * np.diag(R[N])) @ occ[N].T / z
                    g = np.einsum("xai,ij,yaj->xy", L[N], R[N], L[N]) / z
                    for x, y in itertools.permutations(range(n), 2):
                        worst["fixedN"] = min(worst["fixedN"], margin(q[x, y], r[x], r[y], g[x, y] ** 2))
    return worst


ok = True
for name, kind in (("|V| <= 2t, random", "inside"), ("V = 2t", 1.0), ("V = 0", 0.0)):
    w = run(kind, True)
    good = min(w["ground"], w["time"], w["thermal"], w["gap"]) > -1e-8 and w["fixedN"] < -1e-3
    ok &= good
    print(f"{name:20s} smallest margin: ground state {w['ground']:+.1e}, imaginary time {w['time']:+.1e}, "
          f"T > 0 {w['thermal']:+.1e}, gap {w['gap']:+.1e} | control, fixed N at T > 0: {w['fixedN']:+.3f}")
for name, kind in (("control V = 2.4t", 1.2), ("control V = 4t", 2.0), ("control V = -2.4t", -1.2)):
    w = run(kind, True)
    good = min(w["ground"], w["thermal"]) < -1e-3
    ok &= good
    print(f"{name:20s} smallest margin: ground state {w['ground']:+.4f}, T > 0 {w['thermal']:+.3f}, gap {w['gap']:+.3f} (negative = violated)")
print("RESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
