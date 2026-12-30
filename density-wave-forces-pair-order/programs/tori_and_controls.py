"""Program 2, written separately from random_graphs.py (other state representation, other route to every number).
 A. exact fractions: ring of four sites at V = 2t (equality |cov| = G/2); one bond with one particle at T > 0 (control);
    one bond, grand canonical, T > 0: |cov| <= G/2 exactly for |V| <= 2t.
 B. complete bipartite graph K_{m,m}, one particle per two sites: |cov| against G/2 for V > 2t (control: must be violated
    for every V > 2t once m > (D+2)/(D-1), D = V/(2t)); the bounds of the paper.
 C. tori: S(k), condensate, gap at fixed N, charge gap: Corollary 1, Theorem 2, Corollaries 3 and 4.
usage: python3 tori_and_controls.py"""
import resource
import sys
from fractions import Fraction as F
from itertools import combinations, product
import numpy as np

ok = True


def check(name, good, text):
    global ok
    ok &= bool(good)
    print(f"{'ok  ' if good else 'BAD '} {name}: {text}")


# ---------------------------------------------------------------- A
conf = list(combinations(range(4), 2))
amp = {c: F(2) if c in ((0, 2), (1, 3)) else F(1) for c in conf}
ring = [(0, 1), (1, 2), (2, 3), (3, 0)]
energy = set()
for c in conf:                                   # H = sum over bonds of -(b*b+h.c.)+2(n-1/2)(n-1/2)
    val = sum(2 * (F(int(x in c)) - F(1, 2)) * (F(int(y in c)) - F(1, 2)) for x, y in ring) * amp[c]
    for x, y in ring:
        if (x in c) != (y in c):
            val -= amp[tuple(sorted(set(c) ^ {x, y}))]
    energy.add(val / amp[c])
norm = sum(a * a for a in amp.values())
for x, y in ((0, 1), (0, 2)):
    cov = sum(a * a for c, a in amp.items() if x in c and y in c) / norm - F(1, 4)
    G = sum(a * amp[tuple(sorted(set(c) ^ {x, y}))] for c, a in amp.items() if y in c and x not in c) / norm
    check("ring of 4, V = 2t", energy == {F(-4)} and abs(cov) == G / 2, f"sites {x},{y}: cov = {cov}, G = {G}, |cov| = G/2 exactly")
for b in (0.5, 2.0, 8.0):                       # one bond, one particle: both sites have density 1/2, never both occupied
    G = np.tanh(b) / 2                           # b = t/T
    check("control, one bond, N = 1 fixed, T > 0", 0.25 > G / 2, f"t/T = {b}: |cov| = 1/4 > G/2 = {G/2:.10f}")
wrong = 0
for b in (0.1, 1.0, 3.0):                       # one bond, grand canonical, site energies -V/2: weights of 00, 10, 01, 11
    for r in (-3.0, -1.5, -1.01, -0.99, -0.5, 0.0, 0.5, 0.99, 1.01, 1.5, 3.0):      # r = V/(2t)
        e, U = np.linalg.eigh(np.array([[0, 0, 0, 0], [0, -r, -1, 0], [0, -1, -r, 0], [0, 0, 0, 0]], float))
        R = (U * np.exp(-b * (e - e[0]))) @ U.T
        R /= np.trace(R)
        cov = R[3, 3] - (R[1, 1] + R[3, 3]) * (R[2, 2] + R[3, 3])
        wrong += (abs(cov) <= R[1, 2] / 2) != (abs(r) < 1)
check("one bond, T > 0, site energies -V/2", wrong == 0, "|cov| <= G/2 exactly for |V| < 2t, 33 cases with V/(2t) from -3 to 3")


# ---------------------------------------------------------------- B
def kmm(m, D):
    j = m / 2
    k = np.arange(m + 1) - j
    w = j * (j + 1) - k[:-1] * (k[:-1] + 1)
    e, U = np.linalg.eigh(np.diag(-2 * D * k * k) - np.diag(w, 1) - np.diag(w, -1))
    f = np.abs(U[:, 0])
    k2 = f * f @ (k * k)
    G = (f[:-1] * f[1:]) @ w / m ** 2
    return -k2 / m ** 2, (2 * k2 - j) / (4 * j * (2 * j - 1)), G   # cov between the halves, cov inside a half, G between the halves


for D in (1.0001, 1.01, 1.5, 3.0):                # ring of four sites = K_{2,2}: closed form of the paper
    c1, _, G = kmm(2, D)
    q = (D + np.sqrt(D * D + 8)) / (2 * np.sqrt(2))
    a, b = q / np.hypot(q, 1), 1 / np.hypot(q, 1)
    check("control ring of 4", abs(c1 + a * a / 4) < 1e-12 and abs(G - a * b / np.sqrt(2)) < 1e-12 and abs(c1) > G / 2, f"V = {2*D}t: |cov| - G/2 = {abs(c1) - G/2:+.2e} > 0")
for D in (1.01, 1.02, 1.05, 1.1, 1.2, 1.5, 2.0):
    first = next(m for m in range(2, 2000) if abs(kmm(m, D)[0]) > kmm(m, D)[2] / 2 + 1e-12)
    m = int((D + 2) / (D - 1) + 1e-9) + 1
    c1, c2, G = kmm(m, D)
    M = min(40 * m, 1200)
    d1, d2, H = kmm(M, D)
    good = first <= m and abs(c1) > G / 2 and G <= D / (2 * m * (D - 1)) and H <= D / (2 * M * (D - 1)) and d1 <= -0.25 * (1 - 2 / ((D - 1) * M))
    check("control K_mm", good, f"V = {2*D:.2f}t: violated at m = {first}, and at m = {m}, the bound of the paper; m = {M}: cov {d1:+.4f} / {d2:+.4f}, G = {H:.5f}")
worst = min(kmm(m, D)[2] / 2 - abs(kmm(m, D)[0]) for m in range(2, 60) for D in (-1, 0, .5, 1))
check("K_mm, |V| <= 2t", worst > -1e-12, f"smallest G/2-|cov| = {worst:+.1e} for m = 2 to 59")


# ---------------------------------------------------------------- C
def torus(sides, N, D):
    sites = list(product(*[range(L) for L in sides]))
    num = {s: i for i, s in enumerate(sites)}
    V, d = len(sites), len(sides)
    step = np.zeros((d, V), int)
    for a in range(d):
        for s in sites:
            step[a, num[s]] = num[tuple((v + (i == a)) % sides[i] for i, v in enumerate(s))]

    def solve(M):
        C = np.array(list(combinations(range(V), M)), dtype=int).reshape(-1, M)
        occ = np.zeros((len(C), V))
        occ[np.arange(len(C))[:, None], C] = 1
        code = occ @ (2.0 ** np.arange(V))
        order = np.argsort(code)
        occ, code = occ[order], code[order]
        H = np.zeros((len(C), len(C)))
        for a in range(d):
            for x in range(V):
                y = step[a, x]
                H[np.arange(len(C)), np.arange(len(C))] += 2 * D * occ[:, x] * occ[:, y]
                rows = np.nonzero(occ[:, x] != occ[:, y])[0]
                target = code[rows] + (1 - 2 * occ[rows, x]) * 2.0 ** x + (1 - 2 * occ[rows, y]) * 2.0 ** y
                H[rows, np.searchsorted(code, target)] -= 1
        e, U = np.linalg.eigh(H)
        return e, np.abs(U[:, 0]), occ, code
    e, f, occ, code = solve(N)
    delta = solve(N + 1)[0][0] + solve(N - 1)[0][0] - 2 * e[0]
    rho = N / V
    k = np.array(list(product(*[range(L) for L in sides])))[1:]
    phase = np.exp(2j * np.pi * (k / np.array(sides)) @ np.array(sites).T)
    S = ((np.abs(phase @ occ.T) ** 2) @ (f * f) / V).max()
    G = 0.0
    for y in range(1, V):
        r = np.nonzero((occ[:, 0] == 1) & (occ[:, y] == 0))[0]
        G += f[r] @ f[np.searchsorted(code, code[r] - 1 + 2.0 ** y)]
    return S, rho, rho + G, e[1] - e[0], delta, V, d


print("     torus, N, V/t: S/V (largest k) | its bound, Corollary 1 | a_0/V | gap at fixed N | half the charge gap | charge gap <= bounds of Corollaries 3 and 4")
for sides, N in (((8,), 2), ((8,), 4), ((12,), 3), ((12,), 6), ((4, 3), 3), ((4, 3), 6), ((4, 4), 3)):
    for D in (0.0, 1.0, 2.0):
        S, rho, a0, gap, delta, V, d = torus(sides, N, D)
        sig = (rho * (1 - rho)) ** 0.5
        bound = (sig * sig + sig * (a0 - rho)) / V
        wave = 4 * d / (S / V)                                      # charge gap <= 4 d t/(s V), s = S/V
        text = f"{'x'.join(map(str, sides)):5s} N={N} V={2*D:.0f}t: {S/V:.4f} | {bound:.4f} | {a0/V:.4f} | {gap:.4f} | {delta/2:.4f} | {delta:.3f} <= {wave/V:.3f}"
        if D <= 1:
            L1, rest = sides[0], V // sides[0]
            twist = 4 * np.pi ** 2 * rest / L1
            fractional = abs(rho * rest - round(rho * rest)) > 1e-9
            good = S / V <= bound + 1e-9 and gap >= delta / 2 - 1e-9 and delta <= wave / V + 1e-9 and (not fractional or delta <= twist)
            check("torus", good, text + (f", <= {twist:.2f} (twist)" if fractional else ""))
        else:
            print("     outside |V| <= 2t   ", text, "" if S / V <= bound else "  <- Corollary 1 violated (control)")
            if (sides, N) in (((12,), 6), ((4, 3), 6)):
                check("control torus", S / V > bound or gap < delta / 2, "at least one of the two statements fails at V = 4t")
peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1e6 if sys.platform == "darwin" else 1e3)
print(f"peak memory {peak:.0f} MB", file=sys.stderr)
print("RESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
