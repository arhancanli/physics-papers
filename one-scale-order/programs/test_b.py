"""Program B, written separately from program A.  Operators are Kronecker products on the full space (spins, and electrons with
Jordan-Wigner signs); sectors are cut out afterwards.  Floating point, small systems.  usage: python3 -I -B test_b.py [quick]"""
import math, sys
from functools import reduce
import numpy as np
gen = np.random.default_rng(7)
I2 = np.eye(2); Z2 = np.diag([1., -1.]); L2 = np.array([[0., 1.], [0., 0.]])          # L2 lowers: |1> -> |0>, basis (|0>,|1>)
kron = lambda fs: reduce(np.kron, fs)
fails = []
def out(good, line):
    if not good: fails.append(line)
    print(("ok      " if good else "VIOLATED ") + line, flush=True)
low = lambda m: np.linalg.eigvalsh(m)[0]
def gs(m): w, v = np.linalg.eigh(m); return w[0], v[:, 0]
def root(m): w, v = np.linalg.eigh(m); return v @ np.diag(np.sqrt(np.clip(w, 0, None))) @ v.conj().T

def spins(n): return [kron([L2 if i == x else I2 for i in range(n)]) for x in range(n)]
def fermions(m): return [kron([Z2 if i < x else L2 if i == x else I2 for i in range(m)]) for x in range(m)]
def cut(ops, charges, values):
    """restrict to the joint sector charge=value (diagonal charges)"""
    keep = np.all([np.abs(np.diag(c) - v) < 1e-9 for c, v in zip(charges, values)], axis=0); return [o[np.ix_(keep, keep)] for o in ops]

def sym(n, f): a = np.array([[f() for _ in range(n)] for _ in range(n)]); a = np.triu(a, 1); return a + a.T

def bosons_two_cells(times, good=True):
    res = []
    for _ in range(times):
        n = int(gen.integers(5, 8)); N = int(gen.integers(1, n)); b = spins(n); nu = [x.T @ x for x in b]
        t = sym(n, lambda: gen.gamma(.7)) * (1 if good else -1); v = sym(n, lambda: gen.normal()); mu = gen.normal(size=n)
        H = -sum(t[x, y] * b[x].T @ b[y] for x in range(n) for y in range(n) if x != y) + sum(v[x, y] * nu[x] @ nu[y] for x in range(n) for y in range(x)) + sum(mu[x] * nu[x] for x in range(n))
        c = [0, 1, 2][: max(1, n // 2)]; d = [x for x in range(n) if x not in c][:3]; ac, ad = sum(b[x] for x in c) / len(c), sum(b[x] for x in d) / len(d)
        lam = float(gen.uniform(.05, .8)); H = H - lam * (ac.T @ ad + ad.T @ ac)
        H, Y, Nc, Nd = cut([H, ac.T @ ad, ac.T @ ac, ad.T @ ad], [sum(nu)], [N]); R = Y + Y.T; D = 1j * (Y - Y.T); E, psi = gs(H); one = np.eye(len(H))
        e = lambda X: float(np.real((X @ psi).conj() @ (H - E * one) @ (X @ psi)))
        dbl = lambda X: float(np.real(psi @ (X @ (H @ X - X @ H) - (H @ X - X @ H) @ X) @ psi)) / 2
        m1 = min(low(H + lam * R - lam * (math.cos(f) * R + math.sin(f) * D)) - E for f in gen.uniform(0, 2 * math.pi, 6))
        if not good: res.append((m1, 0, 0, 0)); continue
        d2 = float(np.linalg.norm(D @ psi) ** 2); f = min(1., math.sqrt(e(D) / lam)); m2 = e(D) - lam * (2 * math.sin(f) * d2 - 2 * (1 - math.cos(f)))
        eta = float(gen.uniform(.05, .8)); B = root(Nc @ Nd + eta ** 2 * one); X = R / 2 - B; u = X @ psi
        m3 = np.linalg.norm((B + R / 2) @ u) / eta + math.sqrt(max(e(X), 0) / (4 * lam * eta)) - np.linalg.norm(u)
        com = lambda p, q: p @ q - q @ p; nr = lambda p: np.linalg.norm(p, 2); A = Nc @ Nd
        ident = nr((B + R / 2) @ X - (R @ R / 4 - B @ B + com(B, R) / 2)) + abs(dbl(X) - e(X)) + nr((R @ R + (D @ D).real) / 4 - (Y @ Y.T + Y.T @ Y) / 2)
        m4 = min(nr(com(A, R)) / (2 * eta) - nr(com(B, R)), nr(com(A, com(A, H))) / (4 * eta ** 2) - nr(com(B, com(B, H)))); res.append((m1, m2, min(m3, m4), ident))
    return np.array(res)

def blocks(times):
    """a chain in pieces: pair hopping of the wrong sign on one scale, weaker than the tail; open or closed, any graph with hops >= 0"""
    a, c0 = 9, 9
    for _ in range(times):
        n = int(gen.integers(5, 8)); N = int(gen.integers(1, n)); b = spins(n); dist = lambda x, y: min(abs(x - y), n - abs(x - y)); al = float(gen.uniform(1, 4)); K = float(gen.uniform(.1, .5))
        l = int(gen.integers(2, n // 2 + 2)); avg = [[(q + i) % n for i in range(l)] for q in range(n)]
        O = sum(sum(b[x] for x in c).T @ sum(b[x] for x in c) for c in avg) / l; hop = lambda k: sum(k(x, y) * b[x].T @ b[y] for x in range(n) for y in range(n) if x != y)
        T = hop(lambda x, y: (dist(x, y) == 1) + K * (1 + dist(x, y)) ** -al); de = K * l ** -al * .999; nu = [x.T @ x for x in b]
        Wd = sum(gen.normal() * nu[x] + gen.normal() * nu[x] @ nu[(x + 1) % n] for x in range(n)); T, O, Wd, S = cut([T, O, Wd, sum(b).T @ sum(b)], [sum(nu)], [N])
        E0 = low(-T); _, p = gs(-T + de * O); _, q = gs(-T + float(gen.uniform(.02, .8)) * Wd); chi = q @ (-T) @ q - E0; c0 = min(c0, q @ O @ q - p @ O @ p, 0)
        a = min(a, q @ O @ q - (p @ O @ p - chi / de), p @ O @ p / n - p @ S @ p / n ** 2)
    return a, c0

def fold(times):
    """two copies: elements >= 0 of psi x psi in the folded basis; the inequality for z_x z_y; Step 1 for all modes on a ring"""
    s = 1 / math.sqrt(2); U = np.zeros((4, 4), complex); U[0, 0] = 1; U[3, 3] = 1; U[:, 1] = [0, s, s, 0]; U[:, 2] = [0, -1j * s, 1j * s, 0]          # copy 2 is the second factor; |10>-> index 2
    wm = 9; wz = 9; wq = 9
    for _ in range(times):
        n = int(gen.integers(3, 6)); N = int(gen.integers(1, n)); b = spins(n); nu = [x.T @ x for x in b]; t = np.array([[1. * (min(abs(x - y), n - abs(x - y)) == 1) for y in range(n)] for x in range(n)])
        j = [0] + [float(gen.uniform(0, .5))] * (n - 1); t = t + np.array([[j[abs(x - y)] for y in range(n)] for x in range(n)])
        H = -sum(t[x, y] * b[x].T @ b[y] for x in range(n) for y in range(n) if x != y); keep = np.abs(np.diag(sum(nu)) - N) < 1e-9; e, v = gs(H[np.ix_(keep, keep)]); psi = np.zeros(2 ** n); psi[keep] = v * np.sign(v.sum())
        T = np.kron(psi, psi).reshape((2,) * (2 * n)).transpose([k for i in range(n) for k in (i, n + i)]).reshape((4,) * n).astype(complex)
        for i in range(n): T = np.moveaxis(np.tensordot(U.conj().T, T, axes=(1, i)), 0, i)
        wm = min(wm, T.real.min(), -np.abs(T.imag).max()); m = N / n - .5
        G = np.array([[psi @ b[x].T @ b[y] @ psi for y in range(n)] for x in range(n)]); sz = [k - .5 * np.eye(2 ** n) for k in nu]
        wz = min(wz, min(psi @ sz[x] @ sz[y] @ psi - m * m + G[x, y] ** 2 for x in range(n) for y in range(x)))
        lhs = rhs = 0; g = G[0, 1]
        for k in range(n):
            p = 2 * math.pi * k / n; sm = sum(np.exp(-1j * p * x) * b[x] for x in range(n)) / math.sqrt(n); lo, up = sm @ psi, sm.conj().T @ psi; a, c = np.linalg.norm(lo) ** 2, np.linalg.norm(up) ** 2
            u_, v_ = (up.conj() @ H @ up).real - e * c, (lo.conj() @ H @ lo).real - e * a; w = math.sin(p) ** 2
            if u_ * a + v_ * c > 1e-12: be = 2 * a * c / (u_ * a + v_ * c); lhs += w * (4 * be * a * c - be ** 2 * (u_ * a + v_ * c))
        wq = min(wq, n * g - lhs)
    return wm, wz, wq

def electrons(times, kind="good"):
    r = 9
    for _ in range(times):
        n = 4; c = fermions(2 * n); up, dn = c[:n], c[n:]; M = int(gen.integers(1, 3)); h = sym(n, lambda: gen.normal()) + 0j
        if kind == "flux": ph = np.triu(gen.uniform(0, 2 * math.pi, (n, n)), 1); h = np.exp(1j * (ph - ph.T)) * (1 - np.eye(n))
        n1, n2 = [x.T @ x for x in up], [x.T @ x for x in dn]; b = [dn[x] @ up[x] for x in range(n)]; q = gen.normal(size=(n, n)); Um = q @ q.T; k = sym(n, lambda: gen.gamma(.5) * .4); v = sym(n, lambda: gen.normal())
        if kind == "indefinite": Um = sym(n, lambda: 4 * gen.normal()) + np.diag(4 * gen.normal(size=n)); k = k * 0
        H = -sum(h[x, y] * (up[x].T @ up[y] + dn[x].T @ dn[y]) for x in range(n) for y in range(n) if x != y) - sum(Um[x, y] * n1[x] @ n2[y] for x in range(n) for y in range(n))
        H = H - sum(k[x, y] * b[x].T @ b[y] for x in range(n) for y in range(n) if x != y) + sum(v[x, y] * (n1[x] @ n1[y] + n2[x] @ n2[y]) for x in range(n) for y in range(x)) + sum(gen.normal() * (n1[x] + n2[x]) for x in range(n))
        Y = (b[0] + b[1]).T @ (b[2] + b[3]) / 4; lam = float(gen.uniform(.1, .9)); H, Y = cut([H, Y], [sum(n1), sum(n2)], [M, M]); E = low(H - lam * (Y + Y.T)); r = min(r, *(low(H - lam * (np.exp(1j * f) * Y + np.exp(-1j * f) * Y.T)) - E for f in (.4, 1.5, 2.5, math.pi)))
    return r

def strong(tuned=True):
    """star of three bonds plus one bond (4 sites, one triangle): lowest energy of the electrons against that of the pairs, with a pair hopping of BOTH signs"""
    n = 4; bonds = [(0, 1), (0, 2), (0, 3), (1, 2)]; c = fermions(2 * n); up, dn = c[:n], c[n:]; b = [dn[x] @ up[x] for x in range(n)]; s = spins(n); w = 0
    n1, n2 = [x.T @ x for x in up], [x.T @ x for x in dn]; nt = [p + q for p, q in zip(n1, n2)]; k = sym(n, lambda: gen.uniform(-.3, .3)); nu = [x.T @ x for x in s]
    kin = sum(o[x].T @ o[y] + o[y].T @ o[x] for x, y in bonds for o in (up, dn)); dd = sum(p @ q for p, q in zip(n1, n2)); nn = sum(nt[x] @ nt[y] for x, y in bonds); pp = sum(k[x, y] * b[x].T @ b[y] for x in range(n) for y in range(n) if x != y)
    P = sum(s[x].T @ s[y] + s[y].T @ s[x] + nu[x] + nu[y] for x, y in bonds) + sum(k[x, y] * s[x].T @ s[y] for x in range(n) for y in range(n) if x != y)
    for U in (25., 50., 100., 200.):
        H = -kin - U * dd - (nn / U if tuned else 0 * nn) - 2 / U * pp
        for M in (1, 2, 3): h, = cut([H], [sum(n1), sum(n2)], [M, M]); p, = cut([-2 / U * P], [sum(nu)], [M]); w = max(w, abs(low(h) + U * M - low(p)) * U * U / n)
    return w

q = "quick" in sys.argv[1:]; k = 8 if q else 40
a = bosons_two_cells(k); out(a[:, 0].min() > -1e-10, f"two cells, bosons, phase on the hops between them: {k} models, energy changes by at least {a[:,0].min():.3e}")
out(a[:, 1:3].min() > -1e-10 and a[:, 3].max() < 1e-9, f"steps 1 and 3 and the commutator bounds: smallest margins {a[:,1].min():.3e} {a[:,2].min():.3e}; identities to {a[:,3].max():.1e}")
x = bosons_two_cells(k, False)[:, 0].min(); out(x < -1e-3, f"control: hops of the wrong sign: CONTROL REFUSED as it must be, {x:.3f}")
x, y = blocks(k); out(x > -1e-10, f"order on one scale for states of low energy: smallest margin {x:.3e}"); out(y < -1e-2, f"control: without the term chi/delta: CONTROL REFUSED as it must be, {y:.3f}")
x, y, z = fold(6 if q else 25); out(min(x, y, z) > -1e-9, f"two copies: components {x:.1e}, z_x z_y {y:.3e}, sum over the modes {z:.3e}")
x = electrons(6 if q else 20); out(x > -1e-10, f"two cells, electrons: energy changes by at least {x:.3e}")
x = electrons(8 if q else 30, "flux"); out(x < -1e-4, f"control: complex hopping: CONTROL REFUSED as it must be, {x:.4f}")
x = electrons(30 if q else 120, "indefinite"); out(x < -1e-4, f"control: indefinite matrix U_xy: CONTROL REFUSED as it must be, {x:.4f}")
x = strong(); out(x < 25, f"electrons against pairs: |difference| U^2/(t^3 V) at most {x:.2f}"); x = strong(False); out(x > 25, f"control: V_1 = 0: CONTROL REFUSED as it must be, {x:.1f}")
print("RESULT test_b " + ("OK, violations 0" if not fails else f"FAILED, {len(fails)} violations")); sys.exit(1 if fails else 0)
