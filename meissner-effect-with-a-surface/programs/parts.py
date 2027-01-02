#!/usr/bin/env python3
"""Tests of the steps of Theorem 2 (hard-core pairs). Floating point except part 1 (upper sums with a margin for rounding).
Not used in the proofs, except part 1, which gives the number 0.23 for the temperature.
Every line ends with ok or BAD; a control is ok when the false statement fails."""
import numpy as np, sys, resource
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import splu
rng = np.random.default_rng(7)
bad = 0
def line(name, good, text):
    global bad
    bad += (not good)
    print(f"{'ok ' if good else 'BAD'} {name}: {text}", flush=True)
def peak():
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return r / (1048576 if sys.platform == "darwin" else 1024)

print("1. The temperature range: 1/8 - T log2/12 - I(T) > 0")
def upper(M):
    """upper bounds of the means over [0,pi]^3 of q+/(2E) and q+ (3/4E)^(1/2): both integrands fall in each k_j,
    so the corner of each cell next to the origin gives an upper sum; the cells touching the origin get E >= 4|k|^2/pi^2."""
    h = np.pi / M; c = np.cos(h * np.arange(M)); a = b = 0.0
    cc = c[:, None] + c[None, :]
    for i in range(M):
        q = (cc + c[i]) / 3
        if i == 0: q = q.copy(); q[0, 0] = -1                     # the cell at the origin is treated apart
        q = q[q > 0]; E = 6 * (1 - q)
        a += (q / (2 * E)).sum(); b += (q * np.sqrt(0.75 / E)).sum()
    r = np.sqrt(3) * h; w = np.pi ** 2 / 4
    a0 = 0.5 * w * (np.pi / 2) * r / np.pi ** 3; b0 = np.sqrt(0.75 * w) * (np.pi / 2) * r ** 2 / 2 / np.pi ** 3
    return (a / M ** 3 + a0) * (1 + 1e-9), (b / M ** 3 + b0) * (1 + 1e-9)
a, b = upper(900); a2, b2 = upper(450)
f = lambda T: 0.125 - T * np.log(2) / 12 - T * a - b
T1 = (0.125 - b) / (np.log(2) / 12 + a)
line("T = 0.23 is allowed", f(0.23) > 1e-4, f"upper sums: mean q+/2E <= {a:.5f}, mean q+ (3/4E)^(1/2) <= {b:.5f}; value at 0.23 >= {f(0.23):.5f}; zero >= {T1:.4f}")
ar, br = 2 * a - a2, 2 * b - b2
line("control: T = 0.26", 0.125 - 0.26 * np.log(2) / 12 - 0.26 * ar - br < 0, f"extrapolated zero {(0.125-br)/(np.log(2)/12+ar):.4f}")

print("2. Two copies: tr exp(-K(U)/T) <= tr exp(-K(1)/T), and the comparison (Lemma 6)")
def ops(N):
    s = np.array([[0, 1.0], [0, 0]]); O = []
    for x in range(N):
        M = np.ones((1, 1))
        for y in range(N): M = np.kron(M, s if y == x else np.eye(2))
        O.append(M)
    return O
def expm(H):
    e, V = np.linalg.eigh(H); return (V * np.exp(e)) @ V.conj().T
def logtr(H, T):
    e = np.linalg.eigvalsh(H); return -e[0] / T + np.log(np.exp(-(e - e[0]) / T).sum())
def two(Sx, bonds, U):
    N = len(Sx) // 2; K = np.zeros_like(Sx[0], complex)
    for (x, y), u in zip(bonds, U):
        for p in (0, 1):
            for q in (0, 1): K -= u[p, q] * Sx[p * N + x].T @ Sx[q * N + y]
    return K + K.conj().T
def contraction(scale=1.0):
    A = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2)); W, s, V = np.linalg.svd(A)
    return scale * (W * np.array([1.0, rng.uniform(0.3, 1)])) @ V
tri = [(1, 0), (2, 1), (0, 2)]; S6 = ops(6); best = -9; ctrl = -9
for T in (0.2, 1.0):
    ref = logtr(two(S6, tri, [np.eye(2)] * 3), T)
    for _ in range(60):
        best = max(best, logtr(two(S6, tri, [contraction() for _ in tri]), T) - ref)
    u = np.eye(2) * 1.05
    ctrl = max(ctrl, logtr(two(S6, tri, [u] * 3), T) - ref)
line("120 random choices of contractions on a triangle", best <= 1e-9, f"largest log of the ratio {best:.3f}")
line("control: matrices of norm 1.05", ctrl > 0, f"log of the ratio {ctrl:.3f}, must be positive")

def setup(N, bonds):
    S = ops(N); Tb = lambda A: [np.exp(1j * a) * S[x].T @ S[y] + np.exp(-1j * a) * S[y].T @ S[x] for (x, y), a in zip(bonds, A)]
    return S, Tb
def excess(rho, H, T, F0):
    e = np.linalg.eigvalsh(rho); e = e[e > 1e-15]
    return np.real(np.trace(rho @ H)) + T * (e * np.log(e)).sum() - F0
def gibbs(H, T):
    e, V = np.linalg.eigh(H); w = np.exp(-(e - e[0]) / T); return (V * (w / w.sum())) @ V.conj().T
bonds = [(1, 0), (2, 1), (3, 2), (0, 3), (2, 0)]; N = 4; S, Tb = setup(N, bonds)
def ratio(p, T):
    """(ex_A(w) + ex_0(phi)) / (1/2) sum |X_b|^2 for Gibbs states with sources; p = field, sources"""
    A, hw, hp = p[:5], p[5:9] + 1j * p[9:13], p[13:17] + 1j * p[17:21]
    HA, H0 = -sum(Tb(A)), -sum(Tb(np.zeros(5))); F0 = -T * logtr(H0, T)
    src = lambda h: sum(h[x] * S[x] + np.conj(h[x]) * S[x].T for x in range(N))
    w, ph = gibbs(HA - src(hw), T), gibbs(H0 - src(hp), T)
    v = [np.trace(w @ s) for s in S]; m = [np.trace(ph @ s) for s in S]
    X = sum(abs(np.conj(m[y]) * v[x] - np.exp(1j * a) * np.conj(m[x]) * v[y]) ** 2 for (x, y), a in zip(bonds, A))
    return (excess(w, HA, T, F0) + excess(ph, H0, T, F0)) / (0.5 * X + 1e-300)
small = 1e9
for T in (0.05, 0.3):
    for s in range(3):
        p = np.concatenate([rng.uniform(-3, 3, 5), rng.normal(0, 1.0, 16)]); r = ratio(p, T); step = 0.5
        for _ in range(500):
            q = p + step * rng.normal(size=21) * (rng.random(21) < 0.4); rq = ratio(q, T)
            if rq < r: p, r = q, rq; step *= 1.2
            else: step *= 0.97
            step = max(step, 1e-3)
        small = min(small, r)
line("comparison: excess over (1/2) sum |X|^2, 6 searches for the smallest ratio", small >= 1, f"smallest ratio found {small:.3f}, must be at least 1")
line("control: the constant 1/2 replaced by 5", small / 10 < 1, f"ratio {small/10:.3f}, must be below 1")

print("3. Weak measurements (Lemma 7) on a ring of 4 sites with one diagonal, Gibbs states, T = 0.3")
def measure(rho, P, s):
    """mean over the results of entropy; channel Q by integration over z"""
    e, V = np.linalg.eigh(P); r = V.conj().T @ rho @ V; zs = np.linspace(e[0] - 7 * s, e[-1] + 7 * s, 161); dz = zs[1] - zs[0]; Sm = 0.0; tot = 0.0
    for z in zs:
        g = (2 * np.pi * s * s) ** -0.25 * np.exp(-(z - e) ** 2 / (4 * s * s)); R = g[:, None] * r * g[None, :]
        p = np.real(np.trace(R)); tot += p * dz
        if p < 1e-14: continue
        l = np.linalg.eigvalsh(R / p); l = l[l > 1e-15]; Sm -= p * dz * (l * np.log(l)).sum()
    Q = lambda X: V @ ((V.conj().T @ X @ V) * np.exp(-(e[:, None] - e[None, :]) ** 2 / (8 * s * s))) @ V.conj().T
    return Sm, Q, tot
wE = wS = 0.0; cE = 0.0
for _ in range(25):
    T = 0.3; A = rng.uniform(-3, 3, 5); HA = -sum(Tb(A)); w = gibbs(HA, T); f = (rng.normal(size=4) + 1j * rng.normal(size=4)) * rng.choice([0.2, 1.0]); s = rng.choice([0.5, 1.0, 3.0])
    P = sum(f[x] * S[x] + np.conj(f[x]) * S[x].T for x in range(4)); Sm, Q, tot = measure(w, P, s)
    l = np.linalg.eigvalsh(w); S0 = -(l * np.log(l)).sum(); P2 = np.real(np.trace(w @ P @ P))
    wS = max(wS, (S0 - Sm) / (0.5 * np.log(1 + P2 / s ** 2)))
    dE = np.real(np.trace(w @ (Q(HA) - HA))); wE = max(wE, dE / (6 * (abs(f) ** 2).sum() / s ** 2))
line("entropy cost over (1/2) log(1 + <P^2>/s^2)", wS <= 1 + 1e-6, f"largest ratio {wS:.3f}")
line("energy cost over 6 sum |f|^2 / s^2", wE <= 1, f"largest ratio {wE:.3f}")
line("control: one tenth of both bounds", wS > 0.1 and wE > 0.1 / 6, "both must fail")

print("4. Mirrors (Lemma 8): log tr exp(-(H + sum (c h^2 - 2 h (S1_x - S1_y)))/T) <= log tr exp(-H/T) on rings")
worst = -9; ctrl = -9
for N_ in (4, 6):
    Sr = ops(N_); ring = [((x + 1) % N_, x) for x in range(N_)]; H = -sum(Sr[x].T @ Sr[y] + Sr[y].T @ Sr[x] for x, y in ring); S1 = [(o + o.T) / 2 for o in Sr]
    for T in (0.1, 1.0):
        ref = logtr(H, T)
        for _ in range(25):
            h = rng.normal(size=N_) * rng.choice([0.05, 0.3, 1.0]); M = H - 2 * sum(hb * (S1[x] - S1[y]) for hb, (x, y) in zip(h, ring))
            worst = max(worst, logtr(M, T) - (h @ h) / T - ref)
        h = 0.3 * (-1.0) ** np.arange(N_); M = H - 2 * sum(hb * (S1[x] - S1[y]) for hb, (x, y) in zip(h, ring))
        ctrl = max(ctrl, logtr(M, T) - 0.25 * (h @ h) / T - ref)
line("c = 1, 100 random fields", worst <= 1e-9, f"largest value {worst:.4f}")
line("control: c = 1/4, staggered field", ctrl > 0, f"value {ctrl:.3f}, must be positive")

print("5. Two measured copies of a slab without field (the wedge bound of Section 6): strip 3 x 3, T = 0.2")
n, L = 3, 3; idx = lambda i, x: i * L + x % L
sb = [(idx(i, x + 1), idx(i, x)) for i in range(n) for x in range(L)] + [(idx(i + 1, x), idx(i, x)) for i in range(n - 1) for x in range(L)]
So = ops(9); Hs = np.zeros((512, 512))
for x, y in sb: M = So[x].T @ So[y]; Hs -= M + M.T
T = 0.2; rho = gibbs(Hs, T); top = 0; locked = 9
def psi(P, s):
    e, V = np.linalg.eigh(P); g = np.exp(-(e[:, None] - e[None, :]) ** 2 / (8 * s * s)); K = V.T @ ((rho @ P + P @ rho) / 2) @ V * g
    K = V @ K @ V.T; return np.array([np.sum(K * o.T) for o in So]), np.sum((rho @ P) * P.T)
for (i, j) in [(0, 0), (0, 1), (0, 2), (1, 2)]:
    P1, P2 = sum(So[idx(i, x)] + So[idx(i, x)].T for x in range(L)) / L, sum(So[idx(j, x)] + So[idx(j, x)].T for x in range(L)) / L
    v, p1 = psi(P1, 1.0); m, p2 = psi(P2, 1.0)
    W = sum((m[y] * v[x] - m[x] * v[y]) ** 2 for x, y in sb); bound = 2 * (p1 + 1) * (p2 + 1) * (2 * 6 / L + T * (p1 + p2) / 2)
    top = max(top, W / bound); locked = min(locked, v.min(), m.min())
line("sum |m v - m v|^2 over its bound", top <= 1, f"largest ratio {top:.2e} (far from sharp); smallest order between any two layers {locked:.3f}")

print("6. Regions of the tree (Proposition 16): resistance between two leaves of side r, times r")
def resistance(shape, hole, r, far):
    """box minus a smaller box; unit current enters evenly in one leaf and leaves evenly in another"""
    n1, n2, n3 = shape; ix = -np.ones(shape, int); mask = np.ones(shape, bool)
    if hole: mask[tuple(slice(a, b) for a, b in hole)] = False
    ix[mask] = np.arange(mask.sum()); I, J = [], []
    for ax in range(3):
        a = np.take(ix, range(shape[ax] - 1), ax).ravel(); b = np.take(ix, range(1, shape[ax]), ax).ravel(); k = (a >= 0) & (b >= 0); I.append(a[k]); J.append(b[k])
    I, J = np.concatenate(I), np.concatenate(J); N = mask.sum(); o = np.ones(len(I))
    Lp = coo_matrix((np.concatenate([-o, -o, o, o]), (np.concatenate([I, J, I, J]), np.concatenate([J, I, I, J]))), shape=(N, N)).tocsc()
    Lp = Lp + coo_matrix(([1e-9], ([0], [0])), shape=(N, N)).tocsc()
    s = np.zeros(N); A = ix[:r, :r, :r].ravel(); B = ix[tuple(slice(c, c + r) for c in far)].ravel(); s[A] += 1 / len(A); s[B] -= 1 / len(B)
    from scipy.sparse.linalg import cg
    d = Lp.diagonal(); from_, _ = cg(Lp, s, rtol=1e-8, maxiter=4000, M=coo_matrix((1 / d, (range(N), range(N))), shape=(N, N)).tocsc())
    return s @ from_
r = 2; cube = []
for k in (8, 16, 32):
    cube.append(r * resistance((k, k, k), ((k // 2, k // 2 + k // 4), (k // 2, k // 2 + k // 4), (k // 2, k // 2 + k // 4)), r, (k - r, k - r, k - r)))
line("cube without a smaller cube, sides 8, 16, 32", cube[2] < 1.15 * cube[1], "r x resistance " + " ".join(f"{c:.3f}" for c in cube) + " (bounded)")
flat = [r * resistance((2, k, k), None, r, (0, k - r, k - r)) for k in (16, 32, 64, 128)]
inc = np.diff(flat)
line("control: flat boxes 2 x k x k, k = 16 .. 128", inc.min() > 0.7 * inc[0] > 0.05, "r x resistance " + " ".join(f"{c:.3f}" for c in flat) + " (grows like the logarithm)")
def one_layer(l, D):
    """largest mean square of f - mean(f) over one layer of a box l x D x D, divided by sum |grad f|^2, times l (by cosine modes)"""
    lam = 2 - 2 * np.cos(np.pi * np.arange(l) / l); mu = 2 - 2 * np.cos(np.pi * np.arange(D) / D); best = 0
    for i in (0, l // 2):
        ph = np.cos(np.pi * np.arange(l) * (i + 0.5) / l) ** 2 * np.where(np.arange(l) == 0, 1.0, 2.0) / l
        q = (ph[1:] / lam[1:]).sum() if l > 1 else 0
        best = max(best, q, (ph / (lam + mu[1])).sum())
    return l * best / D ** 2
c1 = [one_layer(l, D) for l in (4, 16, 64, 256) for D in (l, 2 * l, 8 * l)]
line("one layer of a box l x D x D, l <= D (step from R to 2R)", max(c1) < 0.5, f"l x mean square / sum |grad f|^2 between {min(c1):.3f} and {max(c1):.3f} for l = 4 .. 256")
c2 = one_layer(256, 16)
line("control: a tall box, l = 16 D", c2 > 1, f"{c2:.2f}")

print("7. The tree of boxes (Proposition 16): sum of all weights <= 10 x (weights of the regions) + K for the top box")
def tree(w, K):
    """w: weights on a grid of leaves (power of two in each direction); returns the regions as lists of leaves"""
    F = {}
    def kids(box):
        cs = [[]]
        long_ = max(b - a for a, b in box)
        for a, b in box: cs = [c + [q] for c in cs for q in ([(a, (a + b) // 2), ((a + b) // 2, b)] if b - a == long_ and b - a > 1 else [(a, b)])]
        return [tuple(c) for c in cs]
    W = lambda box: w[tuple(slice(a, b) for a, b in box)].sum()
    regions = []
    def run(box):
        """box has weight >= K. Follow the unbranched chain below it."""
        group, acc = [], 0.0
        while True:
            ch = kids(box) if max(b - a for a, b in box) > 1 else []
            heavy = [c for c in ch if W(c) >= K]; light = [c for c in ch if W(c) < K]
            if not heavy: regions.append([box]); return                      # a minimal box
            if len(heavy) > 1:
                for c in heavy: run(c)
                return
            group += light; acc += sum(W(c) for c in light); box = heavy[0]
            if acc >= K: regions.append(group); group, acc = [], 0.0
    top = tuple((0, s) for s in w.shape)
    if W(top) >= K: run(top)
    return regions, W
worst = 0; over = 0; lo = 9e9; hi = 0; alone = 9
for trial in range(200):
    shape = [(4, 32, 32), (8, 8, 8), (2, 64, 64)][trial % 3]; K = 8.0
    w = rng.pareto(rng.choice([0.4, 0.8, 2.0]), shape) * rng.choice([0.003, 0.05, 0.5]); w = np.minimum(w, 64.0)
    if trial % 4 == 0: w = np.zeros(shape); w[:2, :8, :8] = 0.4; w[0, 0, 0] = 9
    reg, W = tree(w, K); cover = np.zeros(shape, int); s = 0
    for g in reg:
        t = sum(W(c) for c in g); s += t; lo = min(lo, t); hi = max(hi, t)
        for c in g: cover[tuple(slice(a, b) for a, b in c)] += 1
    over = max(over, cover.max()); worst = max(worst, w.sum() / (10 * s + K)); mins = sum(W(g[0]) for g in reg if len(g) == 1)
    if s: alone = min(alone, mins / w.sum())
line("200 random weights, leaves of weight up to 8K", worst <= 1 and over <= 1 and lo >= 8.0, f"largest ratio {worst:.3f}; regions disjoint; weight of a region between {lo:.1f} and {hi:.1f} (K = 8)")
line("control: minimal boxes only, constant 1", alone < 1, f"they carry as little as {alone:.2f} of the weight")

print("8. One face (Lemma 17): 4(1 - cos a + rho sin a) >= rho b - b^2, a = b/4 + k pi/2")
bb = np.linspace(-13, 13, 40001)[:, None]; aa = bb / 4 + np.arange(4) * np.pi / 2
m = min((4 * (1 - np.cos(aa) + rh * np.sin(aa)) - rh * bb + bb ** 2).min() for rh in np.linspace(0, 0.5, 26))
m2 = min((4 * (1 - np.cos(aa) + rh * np.sin(aa)) - rh * bb + 0.02 * bb ** 2).min() for rh in np.linspace(0, 0.5, 26))
line("constant 1", m > -1e-12, f"smallest value {m:.2e}"); line("control: constant 0.02", m2 < 0, f"smallest value {m2:.3f}, must be negative")
print(f"peak memory {peak():.0f} MB; {bad} bad"); sys.exit(1 if bad else 0)
