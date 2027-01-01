#!/usr/bin/env python3
"""Searches that try to break the three limits. Independent of verify.py: five-point scheme, potentials at the corners
of square cells, bond conductance = mean of the two cells beside it, contacts = tied points, gradients by the adjoint
method; many cells are flipped at once, then fewer, down to single cells. Fixed seeds and numbers of starts.
(I) and (III) hold exactly for such a network too; (II) holds up to the error of the grid."""
import sys, time, resource, platform
from fractions import Fraction as Q
import numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import splu
T0 = time.time(); BAD = []
def peak():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return m / 1048576 if platform.system() == "Darwin" else m / 1024
def check(name, ok, info="", control=False):
    if peak() > 280: print("STOP: memory"); sys.exit(3)
    print(("ok    " if ok else "FAIL  ") + ("CONTROL refused: " if control else "") + name + ("  " + info if info else ""), flush=True)
    if not ok: BAD.append(name)
class Net:
    """nx by ny cells; groups = contacts as lists of points; aniso: separate values for the two directions"""
    def __init__(s, nx, ny, groups, aniso=False):
        id = np.arange((nx + 1) * (ny + 1)).reshape(nx + 1, ny + 1); P = id.ravel().copy(); g0 = []
        for g in groups: q = np.array([id[p] for p in g]); P[q] = q[0]; g0.append(q[0])
        u, inv = np.unique(P, return_inverse=True); M = inv[id]; s.N = len(u); s.at = [inv[q] for q in g0]; s.nodes = M
        a, b, c, d = M[:-1, :-1].ravel(), M[1:, :-1].ravel(), M[1:, 1:].ravel(), M[:-1, 1:].ravel()
        s.m = len(a); s.size = s.m * (2 if aniso else 1); s.aniso = aniso; s.e = [(a, b), (d, c), (a, d), (b, c)]
        s.I = np.concatenate([np.concatenate([p, q, p, q]) for p, q in s.e]); s.J = np.concatenate([np.concatenate([p, q, q, p]) for p, q in s.e])
    def mat(s, x):
        gx, gy = (x[:s.m], x[s.m:]) if s.aniso else (x, x)
        return sp.csc_matrix((np.concatenate([np.concatenate([g, g, -g, -g]) / 2 for g in (gx, gx, gy, gy)]), (s.I, s.J)), (s.N, s.N))
    def bil(s, u, v):
        t = [(u[p] - u[q]) * (v[p] - v[q]) / 2 for p, q in s.e]
        return np.concatenate([t[0] + t[1], t[2] + t[3]]) if s.aniso else sum(t)
    def solver(s, x):
        lu = splu(s.mat(x)[1:, 1:].tocsc())
        def f(b): u = np.zeros(b.shape); u[1:] = lu.solve(b[1:]); return u
        return f
    def src(s, p, q): f = np.zeros(s.N); f[s.at[p]] += 1; f[s.at[q]] -= 1; return f
def slope(net, a, b, R0, x):
    """F = rise of the reading R0/R per uniform increment of all cells, and its gradient"""
    f = net.solver(x); ua = f(a); ub = f(b); R = b @ ua; N = net.bil(ua, ub).sum(); K0 = net.mat(np.ones(net.size)); p, q = f(K0 @ ub), f(K0 @ ua)
    return R0 * N / R**2, R0 * (-(net.bil(p, ua) + net.bil(q, ub)) / R**2 + 2 * N * net.bil(ua, ub) / R**3)
def climb(fun, size, c, sign, starts, rng, block=None):
    top = -1e99; best = None
    for k in range(starts):
        x = block(rng) if block and k % 3 == 0 else np.where(rng.random(size) < rng.uniform(.15, .85), 1., c)
        F, g = fun(x); m = size // 4
        while m >= 1:
            gain = sign * g * np.where(x > 1, 1 - c, c - 1); o = np.argsort(-gain)[:m]; o = o[gain[o] > 0]
            if len(o) == 0: break
            y = x.copy(); y[o] = np.where(x[o] > 1, 1., c); F2, g2 = fun(y)
            if sign * F2 > sign * F + 1e-12: x, F, g = y, F2, g2; m = min(size // 4, 2 * m)
            else: m = len(o) // 2
        if sign * F > top: top, best = sign * F, x
    return sign * top, best
lim = lambda c: (1 + c)**2 / (4 * c); Lam = lambda c: 4 * np.arctan(c**-.5); ub = lambda Z: 2 / np.expm1(Z); two = 3 + 8**.5
def bar(n, d, full):
    nx = int(round((d + 2) * n)); G = [[(i, j) for j in range(n + 1)] for i in (0, nx)] + [[(n, n)], [(int(round(n + d * n)), n)]]
    net = Net(nx, n, G[:2] if full else G); a = net.src(0, 1); b = a if full else net.src(2, 3); R0 = b @ net.solver(np.ones(net.size))(a)
    def block(rng, c): w = n // 4; return np.kron(np.where(rng.random((-(-nx // w), 4)) < .5, 1., c), np.ones((w, w)))[:nx].ravel()
    return net, a, b, R0, block
quick = "quick" in sys.argv; st = lambda k: max(3, k // 20) if quick else k

print("== (I) contacts across the full width, patches W/12, current over 3 W")
net, a, b, R0, block = bar(12, 1, True); keep = {}
for c in (2., two, 10.):
    r = np.random.default_rng(1); fun = lambda x: slope(net, a, b, R0, x)
    hi, X = climb(fun, net.size, c, 1, st(200), r, lambda r: block(r, c)); lo, _ = climb(fun, net.size, c, -1, st(60), r, lambda r: block(r, c)); keep[c] = X
    e = 1e-5; q = R0 * (1 / (b @ net.solver(X + e)(a)) - 1 / (b @ net.solver(X)(a))) / e
    check(f"c={c:.3f}: search stays between 1 and {lim(c):.5f}", lo > 1 - 1e-9 and hi < lim(c) + 1e-9 and abs(q - hi) < 1e-3, f"{lo:.5f} to {hi:.5f}, difference quotient {q:.5f}")
# contact resistance, even or uneven along the face, that does not change with the increment
w = 0; low = 9; r = np.random.default_rng(2); nx, n = 36, 12; fr = Net(nx, n, []); K0 = sp.block_diag([fr.mat(np.ones(fr.size)), sp.csc_matrix((2, 2))]).tocsc(); N = fr.N
for k in range(60):
    c = (2., two, 10.)[k % 3]; x = keep[c] if k % 4 == 0 else np.where(r.random(fr.size) < r.uniform(.1, .6), 1., c)
    A = sp.block_diag([fr.mat(x), sp.csc_matrix((2, 2))]).tolil(); s = 10**r.uniform(-1, 2)
    for e, i in ((0, 0), (1, nx)):
        for j in range(n + 1):
            g = s * 10**r.uniform(-1, 1); p = fr.nodes[i, j]; z = N + e; A[p, p] += g; A[z, z] += g; A[p, z] -= g; A[z, p] -= g
    f = np.zeros(N + 2); f[N], f[N + 1] = 1, -1; u = np.zeros(N + 2); u[1:] = splu(A.tocsc()[1:, 1:]).solve(f[1:]); F = R0 * (u @ (K0 @ u)) / (f @ u)**2; w = max(w, F / lim(c)); low = min(low, F)
check("with contact resistance, even or uneven: upper limit kept", w < 1, f"largest share {w:.3f}")
check("1 <= F with contact resistance", low < .9, f"{low:.3f}", True)

print("== (I) broken by side probes: largest and smallest slope found, patches W/8, probes = one point on the edge, end faces W away"); top = {}
for d in (.5, 1, 2, 4):
    net, a, b, R0, block = bar(8, d, False)
    for c in (2., 4., 5., two):
        r = np.random.default_rng(3); fun = lambda x: slope(net, a, b, R0, x); hi, X = climb(fun, net.size, c, 1, 2000 if (d, c) == (.5, 4.) else st(400), r, lambda r: block(r, c)); lo, _ = climb(fun, net.size, c, -1, st(150), r, lambda r: block(r, c)); top[d, c] = hi
        print(f"note  probes {d:g} W apart, c={c:.2f}: {lo:.3f} to {hi:.3f}  (full faces 1 to {lim(c):.3f})", flush=True)
net, a, b, R0, block = bar(16, 1, False)
for c in (4., 5.):
    r = np.random.default_rng(3); fun = lambda x: slope(net, a, b, R0, x); hi, X = climb(fun, net.size, c, 1, st(200), r, lambda r: block(r, c)); top[1, c] = max(hi, top[1, c]); lo, _ = climb(fun, net.size, c, -1, st(50), r, lambda r: block(r, c))
    print(f"note  the same with patches W/16, probes 1 W apart, c={c:.2f}: {lo:.3f} to {hi:.3f}", flush=True)
check("limit of (I) used for side probes", all(top[d, c] > lim(c) for d in (.5, 1, 2) for c in (4., two)), f"{top[1, two]:.3f} > {lim(two):.3f}", True)
check("c < 4 excludes two channels for side probes at any distance", top[.5, 4.] > 2, f"{top[.5, 4.]:.3f} at c = 4, probes W/2 apart", True)
check("probes at least W apart, c = 4: nothing above 2 found", max(top[d, 4.] for d in (1, 2, 4)) < 2, f"largest {max(top[d, 4.] for d in (1, 2, 4)):.3f}")

print("== (II) current and voltage pair: patches of width W/4 on both edges, clear distance L, cells W/12")
n = 12
def nonlocal_(c, L, aniso, starts, seed):
    w = n // 4; l = int(L * n); nx = l + 2 * n; rim = lambda i, j: [(k, j) for k in range(i, i + w + 1)]
    net = Net(nx, n, [rim(n - w, 0), rim(n - w, n), rim(n + l, 0), rim(n + l, n)], aniso); a, b = net.src(0, 1), net.src(2, 3)
    def fun(x):
        f = net.solver(x); u, v = f(a), f(b); A, B, R = a @ u, b @ v, b @ u; t = abs(R) / np.sqrt(A * B)
        return t, -np.sign(R) * net.bil(u, v) / np.sqrt(A * B) + t / 2 * (net.bil(u, u) / A + net.bil(v, v) / B)
    good = np.tile(np.where((np.arange(n) < n // 4) | (np.arange(n) >= 3 * n // 4), c, 1.), nx * (2 if aniso else 1))
    return climb(fun, net.size, c, 1, starts, np.random.default_rng(seed), lambda r: np.where(r.random(net.size) < .05 * r.random(), 1 + c - good, good))[0]
w = 0
for c in (1., 4., 15.3):
    for L in (1, 2): t = nonlocal_(c, L, False, st(150) if c > 1 else 1, 4); w = max(w, t / ub(Lam(c) * L)); print(f"note  c={c}, L={L} W: {t:.5f}, limit {ub(Lam(c)*L):.5f}", flush=True)
check("search with edge patches stays below the limit", w < 1, f"largest share {w:.3f}")
t = nonlocal_(4., 4, True, st(60), 5); check("limit of patches without preferred direction used for patches with own axes", t > ub(Lam(4.) * 4), f"c=4, L=4 W: {t:.5f} > {ub(Lam(4.)*4):.5f}; limit for own axes {ub(2*np.pi):.5f}", True)
# strongest possible feeds: currents spread along the ends x=0 and x=L, best profiles from a singular value decomposition
w = ch = 0; n = 16
for c in (1., 4., 15.3):
    for L in (.25, .5, 1, 2):
        nx = int(L * n); net = Net(nx, n, []); E = np.concatenate([net.nodes[0], net.nodes[nx]]); m = n + 1; B = np.zeros((net.N, 2 * m)); B[E, np.arange(2 * m)] = 1; V = np.linalg.svd(np.ones((1, m)))[2][1:].T
        def fun(x):
            f = net.solver(x); P = np.zeros((net.N, 2 * (m - 1))); P[:, :m - 1] = B[:, :m] @ V; P[:, m - 1:] = B[:, m:] @ V
            U = f(P); G = P.T @ U; k = m - 1; La, Lb = np.linalg.cholesky(G[:k, :k]), np.linalg.cholesky(G[k:, k:]); S = np.linalg.solve(La, np.linalg.solve(Lb, G[k:, :k]).T); p, s, q = np.linalg.svd(S)
            pa, pb = np.linalg.solve(La.T, p[:, 0]), np.linalg.solve(Lb.T, q[0]); u, v = U[:, :k] @ pa, U[:, k:] @ pb; return s[0], -net.bil(u, v) + s[0] / 2 * (net.bil(u, u) + net.bil(v, v))
        good = np.tile(np.where((np.arange(n) < n // 4) | (np.arange(n) >= 3 * n // 4), c, 1.), nx)
        t, _ = climb(fun, net.size, c, 1, st(20) if c > 1 else 1, np.random.default_rng(6), lambda r: np.where(r.random(net.size) < .05 * r.random(), 1 + c - good, good)); Z = Lam(c) * L if c > 1 else nx * 2 * np.arcsinh(np.sin(np.pi / 2 / n)); w = max(w, t / ub(Z))   # c = 1: the exact rate of this grid, sinh(k h/2) = sin(pi h/2)
        ch = max(ch, abs(t * np.cosh(Z) - 1)); print(f"note  feeds spread along the ends, c={c}, L={L} W: {t:.5f}, 1/cosh {1/np.cosh(Z):.5f}, limit {ub(Z):.5f}", flush=True)
check("search with the strongest feeds stays below the limit", w < 1, f"largest share {w:.3f}; largest distance from 1/cosh(Lambda L) {100*ch:.2f} per cent")

print("== (III) a square with alternating contacts on its rim: how uneven before the sign turns?"); n = 12
for name, pos in (("places A", ((0, 0), (1, .25), (1, 1), (0, .6))), ("places B", ((0, .2), (1, .1), (.6, 1), (0, .9)))):
    net = Net(n, n, [[(int(round(x * n)), int(round(y * n)))] for x, y in pos]); a, b = net.src(0, 2), net.src(1, 3); f = net.solver(np.ones(net.size)); R = b @ f(a); b = b * np.sign(R); R = abs(R); g = np.sqrt((a @ f(a)) * (b @ f(b))) / R; th = (g + 1) / (g - 1); low = []
    for c in (1 + .99 * (th - 1), th**3, th**8):
        def fun(x): f = net.solver(x); u, v = f(a), f(b); return b @ u / R, -net.bil(u, v) / R
        low.append((c, climb(fun, net.size, c, -1, st(200), np.random.default_rng(7))[0]))
    txt = ", ".join(f"{v:.3f} at c={c:.3f}" for c, v in low); check(f"{name}: g = {g:.2f}, sign safe below c = {th:.3f}", low[0][1] > 0, "least R4'/R4: " + txt); check(f"{name}: sign safe at every c", low[2][1] < 0, f"{low[2][1]:.3f}", True)
ring = lambda r12, r24, r13, r34: (r24 * r13 - r34 * r12) / (r12 + r24 + r13 + r34)
s, r = Q(7), Q(4); g = (s + r) / (s - r); th = (g + 1) / (g - 1); v = [ring(r * th * k, s, s, r * th * k) for k in (Q(99, 100), 1, Q(101, 100))]
check("ring of four resistors, exact: sign turns exactly at (g+1)/(g-1)", v[0] > 0 and v[1] == 0 and v[2] < 0, f"threshold {th}, R4' = {v[0]}, {v[1]}, {v[2]}")
print(f"peak {peak():.0f} MB, {time.time()-T0:.0f} s; {'ALL PASSED' if not BAD else 'FAILED: ' + '; '.join(BAD)}"); sys.exit(bool(BAD))
