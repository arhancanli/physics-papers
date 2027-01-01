# Two and three particles in a trap: distances of pair sums of levels, first-order formula, virial inequality.
# Floating point; no part of a proof. Cases marked "control" must fail. Needs numpy and scipy.
import itertools, resource, sys
import numpy as np
from scipy.linalg import eigh
RNG = np.random.default_rng
ok = True
def check(name, cond):
    global ok; ok &= bool(cond); print("   ", "pass" if cond else "FAILED", "|", name)
def peak():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return m / 1e6 if sys.platform == "darwin" else m / 1e3
def guard():
    if peak() > 280: sys.exit("own limit of 280 MB reached")
def kinetic(n, dx):                       # -(1/2) d^2/dx^2 on a uniform grid, sinc functions
    d = np.subtract.outer(np.arange(n), np.arange(n)); s = np.where(d == 0, 1, d)
    return np.where(d == 0, np.pi**2 / 6, (-1.0)**d / s**2) / dx**2
def orbitals(h, M): e, c = eigh(h, subset_by_index=[0, M - 1]); return e, c      # columns, sum c^2 = 1
def integrals(c, vmat):                   # (ab|cd) as matrix over pairs a<=b
    M = c.shape[1]; idx = list(itertools.combinations_with_replacement(range(M), 2)); pos = np.zeros((M, M), int)
    for n, (a, b) in enumerate(idx): pos[a, b] = pos[b, a] = n
    r = np.array([c[:, a] * c[:, b] for a, b in idx]); return r @ vmat @ r.T, pos
def levels(N, s, e, G, pos, Q, L, lam=1.0, vec=False):
    """N = 2, 3 bosons (s=1) or fermions of one spin state (s=-1); product states with index sum <= Q."""
    M = len(e); comb = itertools.combinations_with_replacement if s > 0 else itertools.combinations
    P = [t for t in comb(range(M), 2) if sum(t) <= Q]; ip = {t: n for n, t in enumerate(P)}
    a, b = np.array(P).T; f = np.where(a == b, np.sqrt(.5), 1.0)
    V = np.outer(f, f) * (G[pos[a[:, None], a], pos[b[:, None], b]] + s * G[pos[a[:, None], b], pos[b[:, None], a]])
    if N == 2: S, H = P, lam * V
    else:                                 # sum over the spectator k of a_k^* V a_k
        S = [t for t in comb(range(M), 3) if sum(t) <= Q]; H = np.zeros((len(S),) * 2)
        for k in range(M):
            I = [n for n, t in enumerate(S) if k in t]
            if not I: continue
            j, g = [], []
            for n in I:
                t = S[n]; i = t.index(k); j.append(ip[t[:i] + t[i + 1:]]); g.append(np.sqrt(t.count(k)) if s > 0 else (-1.0)**i)
            H[np.ix_(I, I)] += lam * np.outer(g, g) * V[np.ix_(j, j)]
    H[np.diag_indices(len(S))] += [sum(e[i] for i in t) for t in S]; guard()
    if vec: w, c = eigh(H.T, overwrite_a=True); return w, c, {t: n for n, t in enumerate(S)}
    return eigh(H.T, eigvals_only=True, overwrite_a=True, subset_by_index=[0, L - 1])
def dist(E):                              # smallest distance of two different pair sums; smallest distance of two levels
    L = len(E); S = np.sort([E[a] + E[b] for a in range(L) for b in range(a, L)]); return np.diff(S).min(), np.diff(E).min()

x = np.linspace(-9, 9, 145); dx = x[1] - x[0]; T = kinetic(len(x), dx); harm = x * x / 2
force = 2 * np.exp(-np.subtract.outer(x, x)**2 / .98)
def dents(r): return sum(r.uniform(-1.5, 1.5) * np.exp(-(x - r.uniform(-3, 3))**2 / 2 / r.uniform(.5, 1)**2) for _ in range(4))

print("1. Line, force 2 exp(-y^2/0.98): smallest distance D of two pair sums of the lowest L levels (error = change with the basis)")
def row(name, N, s, U, L, Qs, v=force):
    e, c = orbitals(T + np.diag(U), Qs[-1] + 1); G, pos = integrals(c, v)
    E = [levels(N, s, e, G, pos, Q, L) for Q in Qs]; D = [dist(z) for z in E]; err = abs(E[1] - E[0]).max()
    print("  %-44s L=%2d  D=%.3e  error of D %.1e  error of levels %.1e  smallest level distance %.2e" % (name, L, D[1][0], abs(D[1][0] - D[0][0]), err, D[1][1]))
    return D[1][0], err, abs(D[1][0] - D[0][0])
for N, s, L, Qs in ((2, 1, 24, (48, 56)), (2, -1, 24, (48, 56)), (3, 1, 14, (28, 35)), (3, -1, 14, (33, 40))):
    nm = "%d %s, " % (N, "bosons" if s > 0 else "fermions")
    D = row(nm + "harmonic trap, control", N, s, harm, L, Qs); check("harmonic trap: D = 0", D[0] < 1e-9)
    for seed in (1, 2): 
        U = harm + dents(RNG(seed)); D = row(nm + "random trap %d" % seed, N, s, U, L, Qs); check("D is larger than 4 times the error of the levels", D[0] > 4 * D[1])
    D = row(nm + "random trap 2, no force, control", N, s, U, L, Qs, 0 * force); check("no force: D = 0", D[0] < 1e-9)
    D = row(nm + "random trap 2, constant force, control", N, s, U, L, Qs, 0 * force + 1); check("constant force: D = 0", D[0] < 1e-9)
r = RNG(5); [r.uniform() for _ in range(36)]; U = harm + dents(r)
D = row("3 fermions, trap of the older test", 3, -1, U, 14, (33, 40)); check("D is larger than 4 times the error of the levels", D[0] > 4 * D[1])

print("2. Plane, two bosons, force 3 exp(-y^2/2): smallest distance of two levels and of two pair sums")
g = np.linspace(-5.5, 5.5, 23); h1 = kinetic(23, g[1] - g[0]); one = np.eye(23); X, Y = [z.ravel() for z in np.meshgrid(g, g, indexing="ij")]
T2 = np.kron(h1, one) + np.kron(one, h1); v2 = 3 * np.exp(-(np.subtract.outer(X, X)**2 + np.subtract.outer(Y, Y)**2) / 2); R2 = X * X + Y * Y
for name, U in (("round trap r^2/2 + r^4/20, control", R2 / 2 + R2**2 / 20), ("the same with three small dents", R2 / 2 + R2**2 / 20 + .5 * np.exp(-(X - .7)**2 - (Y + .4)**2) - .4 * np.exp(-(X + .9)**2 - (Y - .2)**2) + .3 * np.exp(-(X - .1)**2 - 2 * (Y - 1.1)**2))):
    D = []
    for M in (36, 45):
        e, c = orbitals(T2 + np.diag(U), M); G, pos = integrals(c, v2); D.append(dist(levels(2, 1, e, G, pos, 99, 12)))
    print("  %-36s levels %.2e (%.2e with fewer orbitals), pair sums %.2e (%.2e)" % (name, D[1][1], D[0][1], D[1][0], D[0][0]))
    check("degenerate" if "control" in name else "not degenerate, pair sums apart", D[1][1] < 1e-6 if "control" in name else min(D[1]) > 1e-4 and abs(D[1][0] - D[0][0]) < .2 * D[1][0])

print("3. Weak force t*P: (E_a+E_d-E_b-E_c)/t against the first-order number p.Wq")
U = harm + dents(RNG(3)); e, c = orbitals(T + np.diag(U), 25); G, pos = integrals(c, force)
J = np.array([[G[pos[i, i], pos[j, j]] for j in range(6)] for i in range(6)]); K = np.array([[G[pos[i, j], pos[i, j]] for j in range(6)] for i in range(6)])
for s, a, d, b, cc in ((1, (0, 1), (2, 3), (0, 2), (1, 3)), (1, (0, 0, 3), (1, 1, 2), (0, 1, 2), (0, 1, 3)), (-1, (0, 1, 4), (2, 3, 4), (0, 2, 4), (1, 3, 4))):
    n = lambda t: np.bincount(t, minlength=6); p, q = n(a) - n(cc), n(a) - n(b); out = []
    W = J + s * K; np.fill_diagonal(W, np.diag(J) if s > 0 else 0); wrong = J - s * K; np.fill_diagonal(wrong, np.diag(J) if s > 0 else 0)
    for t in (.02, .01, .005, 0):
        w, C, ind = levels(len(a), s, e, G, pos, 24, 0, t, True); E = [w[np.argmax(abs(C[ind[z]]))] for z in (a, d, b, cc)]; out.append(E[0] + E[1] - E[2] - E[3])
    z = [(out[i] - out[3]) / t for i, t in enumerate((.02, .01, .005))]; lim = 2 * z[2] - z[1]
    print("  %s %s+%s-%s-%s: %.5f %.5f %.5f, extrapolated %.5f, formula %.5f, exchange with the wrong sign %.5f" % ("bosons  " if s > 0 else "fermions", a, d, b, cc, *z, lim, p @ W @ q, p @ wrong @ q))
    check("formula right, wrong sign refused", abs(lim - p @ W @ q) < 2e-3 and abs(lim - p @ wrong @ q) > 2e-2)

print("4. Hard walls, two bosons, soft force: V = 2<T> - <x.U'> - <y.v'> against the wall term (1/2) sum (x.n)|d_n psi|^2")
def virial(l, r, U, dU, M=34, n=1200):
    z = l + (np.arange(n) + .5) * (r - l) / n; w = (r - l) / n; k = np.arange(1, M + 1) * np.pi / (r - l)
    f = np.sqrt(2 / (r - l)) * np.sin(np.outer(k, z - l)); al = np.sqrt(2 / (r - l)) * k; ar = al * (-1.0)**np.arange(1, M + 1)
    u = (f * U(z) * w) @ f.T; du = (f * z * dU(z) * w) @ f.T; zz = z[::4] * 0 + z[::4]; ff = f[:, ::4]; y = np.subtract.outer(zz, zz)
    S = [(a, b) for a in range(M) for b in range(a, M) if a + b <= M]; A = np.array([ff[a] * ff[b] * (4 * w) for a, b in itertools.combinations_with_replacement(range(M), 2)])
    _, pos = integrals(np.eye(M), np.eye(M)); v = 3 * np.exp(-y * y / .08); dv = -y * y / .04 * v; a, b = np.array(S).T; F = np.where(a == b, np.sqrt(.5), 1.)
    def two(G): return np.outer(F, F) * (G[pos[a[:, None], a], pos[b[:, None], b]] + G[pos[a[:, None], b], pos[b[:, None], a]])
    def one(m): i = np.eye(M); D = lambda p, q, s, t: m[p[:, None], q] * i[s[:, None], t]; return np.outer(F, F) * (D(a, a, b, b) + D(b, b, a, a) + D(a, b, b, a) + D(b, a, a, b))
    t = one(np.diag(k * k / 2)); w_, C = np.linalg.eigh(t + one(u) + two(A @ v @ A.T)); C = C[:, :8]; ex = lambda O: np.einsum("ij,ik,kj->j", C, O, C)
    V = 2 * ex(t) - ex(one(du)) - ex(two(A @ dv @ A.T)); wall = ex(one((r * np.outer(ar, ar) - l * np.outer(al, al)) / 2)); guard(); return V, wall
U = lambda z: 40 * z; dU = lambda z: 40 + 0 * z
for l, r in ((-.7, 1.), (.3, 1.3)):
    V, wall = virial(l, r, U, dU); star = l < 0
    print("  walls at %.1f and %.1f (%s about 0): smallest V over 8 levels %.3f, largest |V - wall term| / |V| %.1e" % (l, r, "star-shaped" if star else "NOT star-shaped, control", V.min(), (abs(V - wall) / abs(V)).max()))
    check("V >= 0" if star else "V >= 0 is violated: the proof stops here", V.min() > 0 if star else V.min() < 0); check("identity with the wall term", (abs(V - wall) / abs(V).max()).max() < .05)
print("peak %d MB |" % peak(), "ALL PASSED" if ok else "SOMETHING FAILED"); sys.exit(0 if ok else 1)
