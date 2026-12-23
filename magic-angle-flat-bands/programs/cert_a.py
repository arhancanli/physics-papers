"""Program A: bands of the Bistritzer-MacDonald model near the magic angle. Double precision; every eigenvalue has an a posteriori error bound,
and every inequality has a slack larger than the rounding error. Units: energies hbar v k_theta, momenta k_theta.
usage: cert_a.py row NAME          Theorem 1.1 for one row of the table (window, K point, Euler number; with the count of Dirac points where it is claimed)
       cert_a.py range NAME I N    piece I (0..N-1) of the N pieces of one parameter box of Theorem 1.3
       cert_a.py gamma             enclosures of six energies at Gamma without rotation of the Dirac matrices (comparison with printed numbers)
       cert_a.py controls          false statements; each must be refuted by a certified energy at one point k"""
import sys, time, math
import numpy as np
# name: w_AB (meV), w_AA/w_AB, hbar v (meV Angstrom), theta (degrees), A (meV), B (meV), radius of the disc at K, exact count of Dirac points claimed
ROWS = {"105-70": (110.0, 0.7, 5944.0, 1.05, 4.6, 36.0, 0.0015, True), "105-80": (110.0, 0.8, 5944.0, 1.05, 5.2, 22.2, 0.0012, True),
        "108-70": (110.0, 0.7, 5944.0, 1.08, 2.6, 40.2, 0.0012, True), "108-80": (110.0, 0.8, 5944.0, 1.08, 2.9, 26.3, 0.0012, False),
        "110-70": (110.0, 0.7, 5944.0, 1.10, 4.4, 42.8, 0.0020, True), "110-80": (110.0, 0.8, 5944.0, 1.10, 3.9, 28.9, 0.0020, True),
        "105-82": (97.5, 79.7 / 97.5, 5253.0, 1.05, 5.1, 17.1, 0.0012, True)}
# name: alpha0, alpha1, kappa0, kappa1, phi0, phi1, window c, cuts in alpha, cuts in kappa
RANGES = {"E1": (0.55, 0.61, 0.6, 0.82, 0.0, 0.011, 0.068, 6, 11), "E2": (0.55, 0.61, 0.0, 0.6, 0.0, 0.011, 0.12, 3, 10), "E3": (0.50, 0.55, 0.0, 0.82, 0.0, 0.011, 0.136, 3, 12)}
KDIRAC = 1.703                                   # |K| in 1/Angstrom
U = 2.0 ** -53
UP = 1 + 1e-12
S3 = math.sqrt(3.0)
q = np.array([[0, -1.0], [S3 / 2, 0.5], [-S3 / 2, 0.5]])
b1, b2 = q[1] - q[0], q[2] - q[0]
Z = np.diag([1.0, -1.0]); X = np.array([[0, 1.0], [1, 0]]); J2 = np.array([[0, 1.0], [-1, 0]])
GAMMA = -q[1]


def units(w, hv, theta):
    e = hv * 2 * KDIRAC * math.sin(math.radians(theta) / 2)
    return e, w / e, math.radians(theta) / 2     # meV per unit, alpha, phi; the rounding errors (below 1e-15) are inside the allowance 1e-12 of `enclose`


# ---------------------------------------------------------------- finite matrices in the real basis sigma_x -> Z, sigma_y -> X, -i sigma_z -> -J2
class Cut:
    """all sites with |Q-c|<=R. T0, TJ, T1: tunnelling matrices belonging to kappa cos(phi), kappa sin(phi) and 1"""

    def __init__(s, c, R, dist=0.0):
        n = int(R) + 4; r = np.arange(-n, n + 1); m = np.array(np.meshgrid(r, r, indexing="ij")).reshape(2, -1).T; L = []
        for l in (0, 1):
            p = m @ np.array([b1, b2]) + l * q[0]; L += [(l, int(a), int(b)) for a, b in m[((p - c) ** 2).sum(1) <= R * R]]
        s.sites, s.n, s.c = L, len(L), np.array(c, float); ix = {x: i for i, x in enumerate(L)}; N = 2 * s.n
        near = lambda x: [(1 - x[0], x[1] + (1 - 2 * x[0]) * d, x[2] + (1 - 2 * x[0]) * e) for d, e in ((0, 0), (1, 0), (0, 1))]
        s.P = np.array([[a, b] for _, a, b in L]) @ np.array([b1, b2]) + np.array([[l] for l, _, _ in L]) * q[0]
        s.T0, s.TJ, s.T1, s.Kx, s.Ky, s.D0 = (np.zeros((N, N)) for _ in range(6)); s.w = np.zeros(s.n)
        for x, i in ix.items():
            if x[0] == 0:
                for j, y in enumerate(near(x)):
                    if y in ix:
                        t = ix[y]; a = 2 * np.pi * j / 3; v = (slice(2 * i, 2 * i + 2), slice(2 * t, 2 * t + 2))
                        s.T0[v] = np.eye(2); s.TJ[v] = -J2; s.T1[v] = np.cos(a) * Z + np.sin(a) * X
        for M in (s.T0, s.TJ, s.T1): M += M.T.copy()
        for y in {y for x in L for y in near(x)} - set(L):          # missing neighbours: weights of the diagonal majorant W
            I = [ix[z] for z in near(y) if z in ix]; s.w[I] += len(I)
        i = np.arange(s.n); s.Kx[2 * i, 2 * i] = 1; s.Kx[2 * i + 1, 2 * i + 1] = -1; s.Ky[2 * i, 2 * i + 1] = s.Ky[2 * i + 1, 2 * i] = 1
        for M, z in ((s.D0, s.P),): M[2 * i, 2 * i] = -z[:, 0]; M[2 * i + 1, 2 * i + 1] = z[:, 0]; M[2 * i, 2 * i + 1] = M[2 * i + 1, 2 * i] = -z[:, 1]
        s.dout = R - dist - 1e-9                                    # |k-Q|>=dout outside the cut, for |k-c|<=dist

    def ham(s, k, al, ka, ph):
        return s.D0 + al * (ka * (np.cos(ph) * s.T0 + np.sin(ph) * s.TJ) + s.T1) + k[:, :1, None] * s.Kx + k[:, 1:, None] * s.Ky


def enclose(c, k, al, ka, ph, E):
    """lower bounds of the eigenvalues of P H P - W and upper bounds of those of P H P + W; Lemma 3.3 on the energy range |E'|<=E"""
    de = c.dout - 3 * al * UP - E; assert de > 0.5
    W = np.repeat(al * al * (1 + ka) ** 2 / de * c.w, 2) * UP; A = c.ham(k, al, ka, ph); n = 2 * c.n; i = np.arange(n); out = []
    for s in (-1, 1):
        M = A.copy(); M[:, i, i] += s * W; w, V = np.linalg.eigh(M); Vt = V.transpose(0, 2, 1); big = abs(w).max(1); fl = 8 * n * n * U
        e1 = np.sqrt(((Vt @ V - np.eye(n)) ** 2).sum((1, 2))) + 2 * fl; r = np.sqrt(((M @ V - V * w[:, None, :]) ** 2).sum((1, 2))) + 4 * fl * (big + 1)
        assert e1.max() < 1e-3; e = (r + 2 * e1 * big) / (1 - e1) + 1e-12; out.append(w + s * e[:, None])
    return out


def bands(c, k, al, ka, ph, E):
    """a>=|E| of the pair, b<=|E| of all other energies (b is cut at E, the end of the range of Lemma 3.3)"""
    E = max(E, 0.5); lo, hi = enclose(c, k, al, ka, ph, E); m = c.n
    return np.maximum(abs(lo[:, m - 1:m + 1]).max(1), abs(hi[:, m - 1:m + 1]).max(1)), np.minimum(np.minimum(-hi[:, m - 2], lo[:, m + 1]), E)


def refute(k, al, ka, ph, A, B):
    """a certified contradiction to 'two energies in [-A,A], all others at |E|>=B' at a point near k (mesh of step 0.01 round k), or None"""
    k = np.array(k); c = Cut(k, 7.5, 0.1); m = c.n; mesh = np.array([k + 0.01 * np.array([i, j]) for i in range(-6, 7) for j in range(-6, 7)]); raw = np.linalg.eigvalsh(c.ham(mesh, al, ka, ph))
    bad = np.maximum(abs(raw[:, m - 1:m + 1]).max(1) - A, B - np.minimum(abs(raw[:, m - 2]), abs(raw[:, m + 1]))); x = mesh[np.argmax(bad)]
    lo, hi = (y[0] for y in enclose(c, x[None], al, ka, ph, 0.6))
    for j in range(m - 4, m + 4):
        if j in (m - 1, m) and (lo[j] > A or hi[j] < -A): return x, lo[j], hi[j], "energy of the pair outside [-A,A]"
        if j not in (m - 1, m) and -B < lo[j] and hi[j] < B: return x, lo[j], hi[j], "another energy inside (-B,B)"
    return None


# ---------------------------------------------------------------- the kite Gamma M K M', one sixth of the zone
NRM = np.array([[0, -1.0], [-S3 / 2, 0.5], [1, 0], [0.5, S3 / 2]]); OFF = np.array([0, 0, S3 / 2, S3 / 2]); CELL = 0.25
outside_kite = lambda p, h: ((p @ NRM.T - abs(NRM).sum(1) * h) > OFF + 1e-9).any(1)
STORE = {}


def cut_for(key, R):
    if (key, R) not in STORE: STORE[key, R] = Cut(GAMMA + (np.array(key) + 0.5) * CELL, R, CELL / math.sqrt(2) + 1e-9)
    return STORE[key, R]


def squares(h):
    g = np.arange(h, 1.05, 2 * h); return np.array([(x, y) for x in g for y in g])


def groups(p, size):
    keys = [tuple(np.floor(x / CELL).astype(int)) for x in p]
    for key in sorted(set(keys)):
        I = np.array([i for i, x in enumerate(keys) if x == key])
        for J in np.array_split(I, len(I) // size + 1): yield key, J


def quarter(p, h): return (p[:, None] + h * np.array([[1, 1], [1, -1], [-1, 1], [-1, -1]])[None]).reshape(-1, 2)


def cover(al, ka, ph, rp, A, B, h=1 / 16):
    """window test on the kite with the Lipschitz bound; rp = radius of the parameter box"""
    p = squares(h); nev = 0
    while len(p):
        p = p[~outside_kite(p, h)]; bad = []
        if not len(p): break
        for key, J in groups(p, 64):
            a, b = bands(cut_for(key, 4.6), GAMMA + p[J], al, ka, ph, B + 0.1); r = (h * math.sqrt(2) + rp) * UP; nev += len(J)
            v = (a + rp > A) | (b - rp < B)
            if v.any(): return False, nev, GAMMA + p[J][np.argmax(v)]
            bad.append(p[J][~((a + r <= A) & (b - r >= B))])
        h /= 2; p = np.concatenate(bad)
        if h < 2.0 ** -11 and len(p): return False, nev, GAMMA + p[0]
        p = quarter(p, h) if len(p) else p
    return True, nev, None


# ---------------------------------------------------------------- second-order test
def pair(c, k, al, ka, ph):
    """orthonormal trial pair V (inverse iteration), A0=V'HV, Ax, Ay, and r>=|(1-VV')HV| in the infinite space"""
    H = c.ham(k, al, ka, ph); G = np.linalg.inv(H + 1e-7 * np.eye(2 * c.n)); i = np.argsort(((c.P - c.c) ** 2).sum(1))[:3]
    V = np.zeros((len(k), 2 * c.n, 2)); V[:, 2 * i, 0] = [1, 0.3, 0.2]; V[:, 2 * i + 1, 1] = [1, 0.5, -0.4]
    for _ in range(14): V = np.linalg.qr(G @ V)[0]
    Vt = V.transpose(0, 2, 1); A0 = Vt @ H @ V; R = H @ V - V @ A0; w = np.repeat(c.w, 2) * (al * (1 + ka)) ** 2
    return V, A0, Vt @ c.Kx @ V, Vt @ c.Ky @ V, np.sqrt((R ** 2).sum((1, 2)) + ((V ** 2).sum(2) * w).sum(1)) * UP + 1e-10


vec = lambda M: np.stack([(M[..., 0, 0] - M[..., 1, 1]) / 2, M[..., 0, 1]], -1)
half = lambda M: (M[..., 0, 0] + M[..., 1, 1]) / 2


def window_and_gap(al, ka, ph, A, B, rho0, count, h=1 / 32):
    """on the kite: pair in [-A,A], all others at |E|>=B; if count: E_+>E_- outside the disc |k-K|<rho0"""
    p = squares(h); pa = np.full(len(p), 9.0); pb = np.zeros(len(p)); nev = 0; ma, mb = 0.0, 9.0
    while len(p):
        o = ~outside_kite(p, h); p, pa, pb = p[o], pa[o], pb[o]; bad, qa, qb = [], [], []; rho = h * math.sqrt(2) * UP
        if not len(p): break
        for key, J in groups(p, 48):
            k = GAMMA + p[J]; V, A0, Ax, Ay, r = pair(cut_for(key, 8.2 if np.hypot(*(GAMMA + (np.array(key) + 0.5) * CELL)) < 0.4 else 6.6), k, al, ka, ph); nev += len(J); a0, b0 = pa[J].copy(), pb[J].copy()
            new = (b0 - rho < B) | (b0 < 0.12) | (a0 + r >= b0 - r)          # otherwise the bounds of the larger square are good enough
            if new.any(): a0[new], b0[new] = bands(cut_for(key, 5.0), k[new], al, ka, ph, B + 0.1)
            v = new & ((a0 > A) | (b0 < B))
            if v.any(): return False, nev, k[np.argmax(v)]
            v0 = np.hypot(*vec(A0).T); beta = b0 - r - rho; e2 = (r + rho) ** 2 / np.maximum(beta - A, 1e-9) + 1e-9
            assert (a0 + r < b0 - r).all() and (abs(half(A0)) + v0 < b0 - r).all()
            Jv = np.stack([vec(Ax), vec(Ay)], -1); nJ = np.sqrt((Jv ** 2).sum((1, 2))); s = np.hypot(half(Ax), half(Ay))
            a = np.minimum(np.where(beta > A, abs(half(A0)) + v0 + (nJ + s) * rho + e2, 9.0), a0 + rho)
            ok = (a <= A) & (b0 - rho >= B)
            if count: ok &= ((v0 - nJ * rho - e2 > 0) & (beta > A)) | (np.hypot(*k.T) + rho < rho0 * (1 - 1e-12))
            if ok.any(): ma = max(ma, a[ok].max()); mb = min(mb, (b0 - rho)[ok].min())
            bad.append(p[J][~ok]); qa.append((a0 + rho)[~ok]); qb.append((b0 - rho)[~ok])
        p = np.concatenate(bad); pa = np.repeat(np.concatenate(qa), 4); pb = np.repeat(np.concatenate(qb), 4); h /= 2
        if h < 2.0 ** -15 and len(p): return False, nev, GAMMA + p[0]
        p = quarter(p, h) if len(p) else p
    return True, nev, (ma, mb)


# ---------------------------------------------------------------- the point K
def rot(t): return np.array([[math.cos(t), -math.sin(t)], [math.sin(t), math.cos(t)]])


def at_K(al, ka, ph, A, B, rho0):
    c = Cut(np.zeros(2), 9.0); k = np.zeros((1, 2)); a0, b0 = bands(c, k, al, ka, ph, B + 0.1); V, A0, Ax, Ay, r = pair(c, k, al, ka, ph); V, r, a0, b0 = V[0], r[0], a0[0], b0[0]
    t = 2 * math.pi / 3; C = np.zeros((2 * c.n,) * 2)
    for i, x in enumerate(c.P):
        d = ((c.P - rot(t) @ x) ** 2).sum(1); j = int(np.argmin(d)); assert d[j] < 1e-18; C[2 * j:2 * j + 2, 2 * i:2 * i + 2] = -rot(t / 2)
    H = c.ham(k, al, ka, ph)[0]; assert abs(C @ H - H @ C).max() < 1e-9 and abs(C @ C @ C - np.eye(2 * c.n)).max() < 1e-9
    dP = r / (b0 - r - a0); trace = float(np.trace(V.T @ C @ V)); sv = np.linalg.svd(np.stack([vec(Ax[0]), vec(Ay[0])], -1))[1]; v = sv[1] - 4 * dP; need = rho0 / (b0 - rho0 - A)
    return abs(trace + 1) + 4 * dP < 1, v > need > 0, "trace of C3 %.6f +- %.1e; v0 >= %.6f, needed %.6f" % (trace, 4 * dP, v, need)


# ---------------------------------------------------------------- Euler number, mesh n x n, equilateral triangles; uses that A, B hold for every k
def euler(al, ka, ph, A, B, n=36):
    M = 10; F = np.zeros((n, n, 2, 2 * M + 1, 2 * M + 1, 2, 2)); dP = 0.0
    for i in range(n):
        for j in range(n):
            k = (i / n) * b1 + (j / n) * b2; c = Cut(k, 7.5); a0, b0 = bands(c, k[None], al, ka, ph, B + 0.1); V, _, _, _, r = pair(c, k[None], al, ka, ph)
            if a0[0] > A or b0[0] < B: return False, "bounds A, B violated on the mesh"
            dP = max(dP, r[0] / (b0[0] - r[0] - a0[0]))
            for s, x in enumerate(c.sites): F[i, j, x[0], x[1] + M, x[2] + M] = V[0][2 * s:2 * s + 2]
    frame = lambda i, j: np.roll(F[i % n, j % n], (i // n, j // n), axis=(1, 2)).reshape(-1, 2)
    ov = lambda u, v: frame(*u).T @ frame(*v); sg = np.zeros((n, n), int); sg[0, 0] = 1; st = [(0, 0)]; smin, orient = 9.0, True
    while st:
        u = st.pop()
        for d in ((1, 0), (0, 1), (1, -1), (-1, 0), (0, -1), (-1, 1)):
            w = (u[0] + d[0], u[1] + d[1]); x = (w[0] % n, w[1] % n)
            if sg[x] == 0: sg[x] = sg[u] * int(np.sign(np.linalg.det(ov(u, w)))); st.append(x)
    total, biggest = 0.0, 0.0
    for i in range(n):
        for j in range(n):
            for T in (((i, j), (i + 1, j), (i, j + 1)), ((i + 1, j), (i + 1, j + 1), (i, j + 1))):
                w = 0.0
                for a, b in ((0, 1), (1, 2), (2, 0)):
                    u, v = T[a], T[b]; o = np.diag([1, sg[u[0] % n, u[1] % n]]) @ ov(u, v) @ np.diag([1, sg[v[0] % n, v[1] % n]])
                    orient &= bool(np.linalg.det(o) > 0); smin = min(smin, np.linalg.svd(o)[1][1]); w += math.atan2(o[1, 0] - o[0, 1], o[0, 0] + o[1, 1])
                w = (w + math.pi) % (2 * math.pi) - math.pi; total += w; biggest = max(biggest, abs(w))
    delta = S3 / n / (B - A) * UP; err = 3 * math.asin(min(1.0, (4 * dP + 4 * dP * dP) / smin)); e = total / (2 * math.pi)
    return bool(orient and delta <= 0.7 and biggest + err < math.pi and abs(abs(e) - 1) < 1e-6), "|e| = %.6f; projections in a triangle differ by <= %.3f; largest angle %.4f + %.4f" % (abs(e), delta, biggest, err)


# ---------------------------------------------------------------- commands
def row(name):
    w, ka, hv, th, Am, Bm, rho0, count = ROWS[name]; sc, al, ph = units(w, hv, th); A = Am / sc * (1 - 1e-12); B = Bm / sc * (1 + 1e-12); t = time.time()
    print("row %s: w_AB %.1f meV, ratio %.6f, hbar v %.0f meV A, theta %.2f; alpha %.7f phi %.7f unit %.4f meV; A %.2f B %.2f meV" % (name, w, ka, hv, th, al, ph, sc, Am, Bm))
    ok, nev, info = window_and_gap(al, ka, ph, A, B, rho0, count)
    print("window%s: %s, %d squares%s" % (" and splitting outside the disc" if count else "", "PROVED" if ok else "NOT PROVED", nev, "; reached: pair within %.3f, others beyond %.3f meV" % (info[0] * sc, info[1] * sc) if ok else " at %s" % info), flush=True)
    k1, k2, s = at_K(al, ka, ph, A, B, rho0); print("K: touching %s, cone %s; %s" % ("PROVED" if k1 else "NOT PROVED", "PROVED" if k2 else ("NOT PROVED" if count else "not used"), s), flush=True)
    e, s = euler(al, ka, ph, A, B); print("Euler number: %s; %s; %.0f s" % ("PROVED" if e else "NOT PROVED", s, time.time() - t))
    good = ok and k1 and e and (k2 or not count); print("RESULT A row %s %s %s" % (name, "with exactly two Dirac points" if count else "without count", "OK" if good else "FAILED"), flush=True)


def range_(name, I, N):
    a0, a1, k0, k1, p0, p1, c, na, nk = RANGES[name]; la = np.linspace(a0, a1, na + 1); lk = np.linspace(k0, k1, nk + 1); t = time.time(); nb = nev = 0; ok = True
    st = [((la[i], la[i + 1]), (lk[j], lk[j + 1]), (p0, p1), 0) for i in range(na) for j in range(nk) if (i * nk + j) % N == I]; m = len(st)
    while st and ok:
        a, k, p, d = st.pop(); ac, kc, pc = ((x[0] + x[1]) / 2 for x in (a, k, p)); da, dk, dp = ((x[1] - x[0]) / 2 * (1 + 1e-9) for x in (a, k, p))
        r = (3 * da, 3 * ac * dk, 3 * ac * k[1] * dp); y = cover(ac, kc, pc, sum(r) * UP, c, c); nev += y[1]
        if y[0]: nb += 1; continue
        if d > 8: ok = False; print("stopped at", a, k, p, y); break
        i = int(np.argmax(r)); x = (a, k, p)[i]; mid = (x[0] + x[1]) / 2
        for z in ((x[0], mid), (mid, x[1])): new = [a, k, p]; new[i] = z; st.append((*new, d + 1))
    print("RESULT A range %s piece %d of %d: %d boxes of the grid, %d after division, %d pairs of matrices, %.0f s %s" % (name, I, N, m, nb, nev, time.time() - t, "OK" if ok else "FAILED"), flush=True)


def gamma():
    good = True
    for ka, printed in ((0.8, (3.697, 24.75)), (0.7, (3.248, 39.11))):
        sc, al, _ = units(110.0, 5944.0, 1.05); c = Cut(GAMMA, 9.0); lo, hi = (x[0] for x in enclose(c, GAMMA[None], al, ka, 0.0, 0.6)); m = c.n; e = [(lo[j] * sc, hi[j] * sc) for j in range(m - 3, m + 3)]
        print("ratio %.1f, no rotation, Gamma, meV:" % ka, " ".join("[%.4f,%.4f]" % x for x in e)); good &= all(abs(abs(v) - printed[0 if j in (2, 3) else 1]) <= (0.0005 if j in (2, 3) else 0.005) for j, x in enumerate(e) for v in x)
    print("RESULT A gamma: agreement with the printed values 3.697, 24.75 and 3.248, 39.11 to all printed digits", "OK" if good else "FAILED")


CONTROLS = (("angle 1.5 degrees", 110.0, 0.8, 5944.0, 1.5, 5.2, 22.2), ("ratio 1", 110.0, 1.0, 5944.0, 1.05, 5.2, 22.2), ("w_AB 125 meV", 125.0, 0.8, 5944.0, 1.05, 5.2, 22.2),
            ("A below the true width", 110.0, 0.8, 5944.0, 1.05, 5.0, 22.2), ("B above the true gap", 110.0, 0.8, 5944.0, 1.05, 5.2, 22.6))


def controls():
    good = True
    for name, w, ka, hv, th, Am, Bm in CONTROLS:
        sc, al, ph = units(w, hv, th); A, B = Am / sc, Bm / sc; ok, nev, k = window_and_gap(al, ka, ph, A, B, 0.0, False); x = None if ok else refute(k, al, ka, ph, A, B)
        print("control %s (A %.1f, B %.1f meV): %s" % (name, Am, Bm, "ACCEPTED" if ok else "refused; " + ("no certified reason" if x is None else "at k = (%.4f, %.4f) certified energy in [%.4f, %.4f] meV: %s" % (*x[0], x[1] * sc, x[2] * sc, x[3]))), flush=True); good &= x is not None
    print("RESULT A controls: all false statements refuted", "OK" if good else "FAILED")


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[:1] == ["row"]: row(a[1])
    elif a[:1] == ["range"]: range_(a[1], int(a[2]), int(a[3]))
    elif a[:1] == ["gamma"]: gamma()
    elif a[:1] == ["controls"]: controls()
    else: print(__doc__)
