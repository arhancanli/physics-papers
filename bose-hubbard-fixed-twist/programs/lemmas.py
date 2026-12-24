"""Tests of single exact statements of Sections 3 to 11 on small systems.  Floating point; fixed seed; no part of the proof.
Usage: lemmas.py [control]   (control: false variants on fixed, stored systems, which must be refuted)"""
import itertools
import sys
import numpy as np
CONTROL = len(sys.argv) > 1 and sys.argv[1] == 'control'
rng = np.random.default_rng(5)
res = []


def say(name, value):
    res.append(bool(value))
    print(('refuted: ' if CONTROL else 'ok   ') + name if value else ('WRONG ' if CONTROL else 'BAD  ') + name, flush=True)


def basis(m, n):
    return [(n,)] if m == 1 else [(k,) + r for k in range(n + 1) for r in basis(m - 1, n - k)]


class Space:                                                  # n modes; matrices of a_i from N to N-1 particles
    def __init__(self, n):
        self.n, self.B, self.I, self.A = n, {}, {}, {}

    def b(self, N):
        if N not in self.B:
            self.B[N] = basis(self.n, N)
            self.I[N] = {c: i for i, c in enumerate(self.B[N])}
        return self.B[N]

    def a(self, i, N):
        if (i, N) not in self.A:
            B, _ = self.b(N), self.b(N - 1)
            m = np.zeros((len(self.B[N - 1]), len(B)))
            for k, c in enumerate(B):
                if c[i]:
                    d = list(c)
                    d[i] -= 1
                    m[self.I[N - 1][tuple(d)], k] = np.sqrt(c[i])
            self.A[i, N] = m
        return self.A[i, N]

    def occ(self, N):
        return np.array(self.b(N), float).reshape(-1, self.n)

    def ham(self, N, bonds, J, u, phase=None, near=0.):
        o = self.occ(N)
        m = np.diag(((o * (o - 1)) @ u / 2 + near * sum(o[:, x] * o[:, y] for x, y in bonds)).astype(complex))
        if N:
            for k, (x, y) in enumerate(bonds):
                h = J[k] * np.exp(1j * (phase[k] if phase is not None else 0)) * self.a(x, N).T @ self.a(y, N)
                m -= h + h.conj().T
        return m


ring = lambda n: [(i, (i + 1) % n) for i in range(n)]


# Lemma 5.1
def second_difference(n, bonds, J, u, near, N):
    S = Space(n)
    E = [np.linalg.eigvalsh(S.ham(M, bonds, J, u, near=near))[0] for M in range(N + 2)]
    return min(E[M + 1] + E[M - 1] - 2 * E[M] for M in range(1, N + 1))


if CONTROL:
    d = second_difference(4, ring(4), np.ones(4), np.full(4, 50.), -6., 3)
    say('Lemma 5.1 with an attraction 6 between neighbours, ring of 4, U = 50: smallest second difference %.3f' % d, d < -1)
else:
    low = min(second_difference(n, ring(n) if n > 2 else [(0, 1)], rng.uniform(0, 2, n), 10**rng.uniform(-1, 2, n), 0., 4) for n in (2, 3, 4) for _ in range(8))
    say('Lemma 5.1: second differences of E_N >= 0 on 24 random rings with N <= 5', low > -1e-9)

# Section 6.1: commutators and elementary bounds
if not CONTROL:
    q = 14
    a = np.diag(np.sqrt(np.arange(1, q)), 1)
    i1 = np.eye(q)
    ax, ay, n = np.kron(a, i1), np.kron(i1, a), np.arange(q)
    fn = lambda f: np.kron(np.diag(f), i1)
    keep = np.array([i < q - 4 and j < q - 4 for i in range(q) for j in range(q)])
    err, okb = 0, True
    for m in (0, .5, 1, 1.5, 2):
        h = lambda k: (k + 1.)**m
        B = fn(h(n)) @ ax
        D = h(n) * (n + 1) - np.where(n > 0, h(n - 1), 0) * n
        c1 = ax.T @ ay @ B - B @ ax.T @ ay + fn(D) @ ay
        c2 = ay.T @ ax @ B - B @ ay.T @ ax - ay.T @ fn(h(n + 1) - h(n)) @ ax @ ax
        N = ax.T @ ax
        c3 = (N @ N - N) / 2 @ B - B @ (N @ N - N) / 2 + N @ B
        err = max(err, *(abs(c[:, keep]).max() for c in (c1, c2, c3)))
        k = np.arange(0, 400)
        Dk = h(k) * (k + 1) - np.where(k > 0, h(k - 1), 0) * k
        okb &= (Dk >= 0).all() and (Dk <= (m + 1) * h(k) + 1e-9 * h(k)).all() and (h(k + 1) - h(k) <= max(m, m * 2**(m - 1)) * h(k) / (k + 1) + 1e-12 * h(k)).all() and (h(k[1:]) <= 2**m * h(k[1:] - 1) + 1e-9).all()
    say('Section 6.1: three commutators for m = 0, 1/2, 1, 3/2, 2; bounds for D and h, n < 400', err < 1e-9 and okb)
    worst = 9.
    for U in (5., 10., 21.5):
        for n_, bonds in ((2, [(0, 1)]), (3, [(0, 1), (1, 2)])):
            S = Space(n_)
            N = int(np.ceil((1 + 26 / U) * n_ - 1e-9))
            worst = min(worst, (np.linalg.eigvalsh(S.ham(N, bonds, np.ones(3), np.full(n_, U)))[0] - 6 * N) / n_)
    say('Lemma 6.2, Step 1: energy - 6m >= number of sites in boxes with r >= 1+26/U (smallest ratio %.1f)' % worst, worst >= 1)

# Lemma 6.3: the transformed field operators
if not CONTROL:
    S, N = Space(4), 3
    z = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
    h, tau = z + z.conj().T, .37
    Y = lambda M: sum(h[i, j] * S.a(i, M).T @ S.a(j, M) for i in range(4) for j in range(4))

    def ex(H, t):
        w, v = np.linalg.eigh(H)
        return (v * np.exp(1j * t * w)) @ v.conj().T
    M1 = ex(h, -tau)
    err = max(abs(ex(Y(N - 1), tau) @ S.a(i, N) @ ex(Y(N), -tau) - sum(M1[i, j] * S.a(j, N) for j in range(4))).max() for i in range(4))
    say('Lemma 6.3: exp(i tau Y) a_i exp(-i tau Y) = sum_j (exp(-i tau h))_ij a_j', err < 1e-10)

# Lemma 7.1
if not CONTROL:
    z = rng.normal(size=(6, 6)) + 1j * rng.normal(size=(6, 6))
    Y, X, s = z + z.conj().T, rng.normal(size=(6, 6)) + 1j * rng.normal(size=(6, 6)), .8
    w, v = np.linalg.eigh(Y)
    zs = np.linspace(w[0] - 12 * s, w[-1] + 12 * s, 6001)
    ks = [(v * ((2 * np.pi * s * s)**-.25 * np.exp(-(t - w)**2 / 4 / s**2))) @ v.conj().T for t in zs]
    mom = [sum(t**k * K @ X @ K for t, K in zip(zs, ks)) * (zs[1] - zs[0]) for k in (0, 1, 2, 4)]
    R = lambda Z: v @ ((v.conj().T @ Z @ v) * np.exp(-(w[:, None] - w[None, :])**2 / 8 / s**2)) @ v.conj().T
    D = lambda Z: (Y @ Z + Z @ Y) / 2
    want = [R(X), R(D(X)), R(D(D(X)) + s**2 * X), R(D(D(D(D(X)))) + 6 * s**2 * D(D(X)) + 3 * s**4 * X)]
    say('Lemma 7.1: four integrals over the result z', max(abs(a - b).max() / abs(b).max() for a, b in zip(mom, want)) < 1e-9)


# Corollary 3.1 with measurement, one operator, and the limit (7.7); ring of 3 sites, two copies with 2+1 particles, field A
def two_copy_setup():
    n, M = 3, 3
    S = Space(2 * n)
    hop = lambda i, j: S.a(i, M).T @ S.a(j, M)
    o = S.occ(M)
    rg = np.random.default_rng(17)
    A, U = rg.normal(size=3), 4.
    rep = np.diag((o * (o - 1)).sum(1) * U / 2)
    B, T = [], []
    for b, (x, y) in enumerate(ring(n)):
        p = np.exp(1j * A[b])
        k, t = p * (hop(x, y) + hop(n + x, n + y)), 1j * p * (hop(x, n + y) + hop(n + x, y))
        B.append(k + k.conj().T)
        T.append(t + t.conj().T)
    K = rep - sum(B)
    E = [np.linalg.eigvalsh(Space(n).ham(N, ring(n), np.ones(3), np.full(3, U)))[0] for N in range(M + 1)]
    psi = []
    for N in (2, 1):
        v = rg.normal(size=len(basis(n, N))) + 1j * rg.normal(size=len(basis(n, N)))
        psi.append(v / np.linalg.norm(v))
    i2, i1_ = ({c: i for i, c in enumerate(basis(n, N))} for N in (2, 1))
    Psi = np.array([psi[0][i2[c[:n]]] * psi[1][i1_[c[n:]]] if sum(c[:n]) == 2 else 0 for c in S.b(M)])
    f = rg.normal(size=3)
    h = rg.normal(size=(6, 6)) + 1j * rg.normal(size=(6, 6))
    h[:3, :3] = h[3:, 3:] = 0
    h = h + h.conj().T
    Y = sum(h[i, j] * hop(i, j) for i in range(6) for j in range(6))
    return K, B, T, min(E[N] + E[M - N] for N in range(M + 1)), Psi, f, Y / 4


if not CONTROL:
    K, B, T, E2, Psi, f, Y = two_copy_setup()
    w, v = np.linalg.eigh(Y)
    ev = lambda X, p=Psi: np.vdot(p, X @ p).real
    W = sum(a * t for a, t in zip(f, T))
    com = lambda X, Z: X @ Z - Z @ X

    def change(eps, s, npt=4001):
        tot = 0.
        for z in np.linspace(w[0] - 10 * s, w[-1] + 10 * s, npt):
            ph = v @ ((2 * np.pi * s * s)**-.25 * np.exp(-(z - w)**2 / 4 / s**2) * (v.conj().T @ Psi))
            zeta = eps * z * f
            zeta = np.where(abs(zeta) <= 1, zeta, 0)
            tot += ev(K, ph) + sum((1 - np.sqrt(1 - c * c)) * ev(b, ph) - c * ev(t, ph) for c, b, t in zip(zeta, B, T))
        return tot * (w[-1] - w[0] + 20 * s) / (npt - 1) - ev(K)
    low = min(ev(K) + change(e, s) - E2 for e in (-1., -.3, .3, 1.) for s in (.2, .5, 1.))
    say('(3.2) after a measurement of Y with feedback: energy above the ground states by at least %.2f' % low, low > 0)
    err = 0
    for t in (-1., .5, 2.):
        lim = ev(com(Y, com(K, Y))) / 8 - t / 2 * ev(Y @ W + W @ Y) + t * t / 2 * sum(a * a * ev(b) for a, b in zip(f, B))
        err = max(err, abs(change(t / 900, 30.) * 900 - lim) / (1 + abs(lim)))
    say('(7.7): s^2 c at s = 30 against the limit, relative difference below 0.01', err < .01)


# Lemma 8.1 in a product of two ground states on a ring of 5 sites with 3 particles, U = 2
def two_point(shift):
    n, N = 5, 3
    S = Space(n)
    psi = np.linalg.eigh(S.ham(N, ring(n), np.ones(n), np.full(n, 2.)).real)[1][:, 0]
    e1, e2 = (z - z.T for z in (np.cos(np.add.outer(k * np.arange(n), 7 * np.arange(n)) + 1.) for k in (2, 3)))
    dn = [S.a(i, N) @ psi for i in range(n)]
    up = [S.a(i, N + 1).T @ psi for i in range(n)]
    # Y(eta) psi x psi = i sum eta_xy (up_x x dn_y + dn_y x up_x), two orthogonal sectors of equal norm
    vec = lambda e: sum(e[x, y] * np.outer(up[x], dn[y]) for x in range(n) for y in range(n))
    direct = 4 * np.sum(vec(e1) * vec(e2))
    ps = 2 * np.pi * np.arange(n) / n
    g = [np.linalg.norm(sum(np.exp(-1j * p * x) * dn[x] for x in range(n)))**2 / n for p in ps]
    F = np.exp(-1j * np.outer(ps, np.arange(n)))
    h1, h2 = (F @ e @ F.conj().T for e in (e1, e2))
    return direct, 4 * np.real(sum(h1[i, j] * np.conj(h2[i, j]) * g[i] * (g[j] + shift) for i in range(n) for j in range(n))) / n**2


if CONTROL:
    d, m = two_point(1 - 2 * 3 / 5)
    say('Lemma 8.1 with the formula for hard cores, gamma+1-2 rho in the place of gamma+1: %.4f against %.4f' % (m, d), abs(d - m) > .1)
else:
    d, m = two_point(1.)
    say('Lemma 8.1: direct computation agrees with the formula in the occupation numbers', abs(d - m) < 1e-9 * (1 + abs(d)))

# Lemma 8.2 in three dimensions, l = 3
if not CONTROL:
    l, r0 = 3., 13
    g = np.arange(-r0, r0 + 1)
    err = 0
    for _ in range(4):
        rs = [tuple(r) for r in rng.integers(-2, 3, size=(3, 3)) if any(r)]
        ka = rng.normal(size=len(rs))
        p, k = rng.uniform(-np.pi, np.pi, (2, 3))
        tot = th = 0
        for r, c in zip(rs, ka):
            for sg in (1, -1):
                f = [np.sum(np.exp(-(g**2 + (g + sg * r[i])**2) / l**2 - 1j * p[i] * g + 1j * (p[i] + k[i]) * (g + sg * r[i]))) for i in range(3)]
                tot += sg * c * np.prod(f)
                th += sg * c * np.exp(-np.dot(r, r) / 2 / l**2) * np.sin(np.dot(p + k / 2, r) * sg)
        err = max(err, abs(tot - 1j * (np.pi * l * l / 2)**1.5 * np.exp(-l * l * (k @ k) / 8) * th))
    say('Lemma 8.2: error at l = 3 below C l^3 exp(-l^2) = 0.0033 C', err < .02)

# (9.1): coefficients of T_{x,j} in momentum space, one dimension, 7 sites
if not CONTROL:
    L, A, x = 7, .3, 2
    ps = 2 * np.pi * np.arange(L) / L
    want = np.zeros((L, L), complex)
    want[x, x + 1], want[x + 1, x] = 1j * np.exp(1j * A), -1j * np.exp(-1j * A)
    got = sum(np.exp(1j * (q - p) * x) * -2 * np.exp(1j * (q - p) / 2) * np.sin(A + (p + q) / 2) * np.outer(np.exp(1j * p * np.arange(L)), np.exp(-1j * q * np.arange(L))) for p in ps for q in ps) / L**2
    say('(9.1): the operators T_b in momentum space', abs(got - want).max() < 1e-12)

# (10.1)
if not CONTROL:
    rat = []
    for l in (4., 8., 16., 32.):
        r = np.arange(1, 160)
        c = np.exp(-1.5 * r**2 / l**2)
        u = np.linspace(1e-3, np.pi - 1e-3, 1000)
        th = 1 + 2 * np.cos(np.outer(u, r)) @ c
        dt = -2 * np.sin(np.outer(u, r)) @ (c * r)
        near = u <= 3 / l
        rat.append((th.max() / l, (abs(dt) / np.sin(u)).max() / l**3, th[near].min() / l, (-dt[near] / u[near]).min() / l**3, (-dt).min() / l**3))
    rat = np.array(rat)
    say("(10.1): theta <= %.2f l, |theta'| <= %.2f l^3 |sin u|, theta >= %.2f l and -theta'/u >= %.2f l^3 for u <= 3/l; l = 4, 8, 16, 32" % (rat[:, 0].max(), rat[:, 1].max(), rat[:, 2].min(), rat[:, 3].min()),
        rat[:, 0].max() < 1.6 and rat[:, 1].max() < .6 and rat[:, 2].min() > .2 and rat[:, 3].min() > .05 and rat[:, 4].min() > -1e-9)


# (11.1) in exact ground states: rings of 3 and 4 sites, two copies with N particles each; best Y for a given f
def ratio_L2(n, N, U, f):
    S = Space(n)
    psi = np.linalg.eigh(S.ham(N, ring(n), np.ones(n), np.full(n, U)).real)[1][:, 0]
    E = {M: np.linalg.eigvalsh(S.ham(M, ring(n), np.ones(n), np.full(n, U)))[0] for M in (N,)}[N]
    dn = [S.a(i, N) @ psi for i in range(n)]
    up = [S.a(i, N + 1).T @ psi for i in range(n)]
    Hu, Hd = S.ham(N + 1, ring(n), np.ones(n), np.full(n, U)).real, S.ham(N - 1, ring(n), np.ones(n), np.full(n, U)).real
    V = [np.outer(up[x], dn[y]) for x in range(n) for y in range(n)]           # a_x^* psi x a_y psi
    act = lambda v: Hu @ v + v @ Hd - 2 * E * v
    Q = np.array([[np.sum(a * act(b)) for b in V] for a in V])                 # <Y [K,Y]> for real antisymmetric or general eta
    g = np.array([[np.sum(a * b) for b in V] for a in V])
    e = np.zeros((n, n))
    for c, (x, y) in zip(f, ring(n)):
        e[x, y] += c
        e[y, x] -= c
    wv = g @ e.ravel()
    G = psi @ (S.a(0, N).T @ S.a(1, N)) @ psi
    # {Y,W} = 4 eta.g.e, [Y,[K,Y]] = 4 eta.Q.eta, sum f^2 <B_b> = 4 G sum f^2; the best eta is Q^-1 g e
    best = np.linalg.pinv(Q, rcond=1e-12) @ wv
    return (4 * best @ wv)**2 / (4 * best @ Q @ best * 4 * G * np.sum(f**2))


if CONTROL:
    q = ratio_L2(4, 2, 1., np.array([1., -1., 1., -1.]))
    say('(11.1) with half of the right side, ring of 4, N = 2, U = 1, f = 1, -1, 1, -1: the largest ratio is %.3f > 1/2' % q, q > .5)
else:
    big = max(ratio_L2(n, N, U, f) for n, N in ((3, 1), (3, 2), (4, 2), (4, 3)) for U in (1., 5., 21.5) for f in [np.ones(n)] + list(rng.normal(size=(6, n))))
    say('(11.1) in exact ground states with the best Y: largest ratio %.3f <= 1' % big, big <= 1 + 1e-9)

# the pointwise inequality after (11.11)
if not CONTROL:
    e, be, k, g = rng.uniform(0, 1, 20000), 10**rng.uniform(-4, 1, 20000), 10**rng.uniform(-3, 1, 20000), 10**rng.uniform(-4, 4, 20000)
    lw = k**2 / 4 / be                                        # lambda_0 w / M
    left, right = e * g, lw * g * g * (g + 1) + be + np.maximum(e + be - k, 0)**2 / 4 / k
    say('Proposition 11.4: the pointwise inequality for 20000 random values', (left <= right * (1 + 1e-12)).all())
print(('RESULT CONTROLS REFUTED' if CONTROL else 'RESULT PASS') if all(res) else 'RESULT FAIL')
