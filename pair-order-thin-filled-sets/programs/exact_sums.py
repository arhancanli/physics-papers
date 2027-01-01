# Exact sums on small lattices for projected BCS states with certainly filled momenta.
# Written from the statements only. Full Fock space of V sites (V <= 10), numpy and scipy.
# Usage: python3 exact_sums.py   (a few seconds, below 280 MB)
import sys, time, resource
import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh
T0 = time.time(); BAD = []; rng = np.random.default_rng(5)
def peak():
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return r / (1 << 20) if sys.platform == 'darwin' else r / 1024
def line(name, ok, text):
    if not ok: BAD.append(name)
    print(f"  {'ok  ' if ok else 'FAILED'} {name}: {text}", flush=True)
    if peak() > 280: sys.exit('memory limit')
def pop(a):
    a = np.array(a, np.int64); c = np.zeros_like(a)
    while a.any(): c += a & 1; a = a >> 1
    return c

class Space:
    "amplitude array [I, J], I = mask of up electrons, J = mask of down electrons"
    def __init__(s, V):
        s.V, s.n = V, 1 << V
        s.m = np.arange(s.n); s.c = pop(s.m); s.par = 1 - 2 * (s.c & 1)
        s.low = [1 - 2 * (pop(s.m & ((1 << y) - 1)) & 1) for y in range(V)]
        s.without = [s.m[(s.m >> y) & 1 == 0] for y in range(V)]
    def up(s, coef, f, w=1.0):   # sum_y coef[y] c+_{y up}; a factor w if y already holds a down electron
        out = np.zeros_like(f)
        for y in range(s.V):
            I = s.without[y]; col = np.where((s.m >> y) & 1, w, 1.0)
            out[I | (1 << y)] += coef[y] * s.low[y][I][:, None] * f[I] * col
        return out
    def dn(s, coef, f, w=1.0):
        out = np.zeros_like(f)
        for y in range(s.V):
            J = s.without[y]; row = np.where((s.m >> y) & 1, w, 1.0) * s.par
            out[:, J | (1 << y)] += coef[y] * f[:, J] * s.low[y][J] * row[:, None]
        return out

def bcs(sp, modes):
    "modes: (theta, A[y], B[y]) for the pair A+ up, B+ down with amplitudes cos, sin"
    f = np.zeros((sp.n, sp.n), complex); f[0, 0] = 1
    for th, A, B in modes:
        h = sp.dn(B, f); h = sp.up(A, h); h *= np.sin(th); f *= np.cos(th); f += h; del h
    return f

def mu(V, Q):
    "norm of Q PP Q on fields of an auxiliary spin and V spins (all sites occupied)"
    st = np.array([s for s in range(1 << (V + 1)) if bin(s).count('1') == (V + 1) // 2]); pos = {int(a): i for i, a in enumerate(st)}
    perm = []
    for y in range(V):
        a = (st >> V) & 1; b = (st >> y) & 1
        t = st ^ ((a ^ b) << V) ^ ((a ^ b) << y); perm.append(np.array([pos[int(k)] for k in t]))
    N = len(st)
    def ap(x):
        f = Q @ x.reshape(V, N)
        for y in range(V): f[y] = (f[y] - f[y][perm[y]]) / 2
        return (Q @ f).ravel()
    return float(eigsh(LinearOperator((V * N, V * N), matvec=ap, dtype=complex), k=1, which='LA', tol=1e-9, v0=rng.normal(size=V * N) + 0j)[0][0])

def analyse(name, V, cells, modes, labels, sea=False, half=None, partial=False):
    """labels[i] = momentum label of mode i (up at p, down at -p); cells = (number of momenta, phase(p,y) table [p][y] normalised over cells,
    orbital of y, minus[p])"""
    nP, ph, orb, minus = cells; norb = max(orb) + 1; sp = Space(V)
    print(f"{name}: V = {V}"); F = bcs(sp, modes)
    nd = sp.c[sp.m[:, None] & sp.m[None, :]].astype(np.int8); w = [float((abs(F[nd == j]) ** 2).sum()) for j in range(V + 1)]
    W = w[0]; II, JJ = np.nonzero(nd == 0); ix = -np.ones((sp.n, sp.n), np.int32); ix[II, JJ] = np.arange(len(II))
    Psi = F[II, JJ]; num = sp.c[II] + sp.c[JJ]; n = float((num * abs(Psi) ** 2).sum() / W / V)
    K = len(II); a = np.zeros((2, V, K), complex); eta = np.zeros((2, V, K), complex); cr = np.zeros((2, V, K), complex)
    for y in range(V):
        b = 1 << y; inI, inJ = (II & b) > 0, (JJ & b) > 0
        g = ~inI & ~inJ; k = ~inI & inJ
        a[0, y, g] = sp.low[y][II[g]] * F[II[g] | b, JJ[g]]; eta[0, y, k] = sp.low[y][II[k]] * F[II[k] | b, JJ[k]]
        cr[0, y, inI] = sp.low[y][II[inI] ^ b] * F[II[inI] ^ b, JJ[inI]]
        k = inI & ~inJ; sg = sp.par[II] * sp.low[y][JJ]
        a[1, y, g] = sg[g] * F[II[g], JJ[g] | b]; eta[1, y, k] = sg[k] * F[II[k], JJ[k] | b]
        cr[1, y, inJ] = (sp.par[II] * sp.low[y][JJ])[inJ] * F[II[inJ], JJ[inJ] ^ b]
    e2 = float((abs(eta) ** 2).sum())
    # relation after the projection, mode by mode
    err = 0
    for th, A, B in modes:
        err = max(err, abs(np.cos(th) * np.tensordot(A.conj(), a[0] + eta[0], 1) - np.sin(th) * np.tensordot(B, cr[1], 1)).max(),
                  abs(np.cos(th) * np.tensordot(B.conj(), a[1] + eta[1], 1) + np.sin(th) * np.tensordot(A, cr[0], 1)).max())
    line('relation u(c Psi + eta) = v P c+ Psi', err < 1e-12, f'largest error {err:.1e}'); line('|eta|^2 = 2 |Phi_1|^2', abs(e2 - 2 * w[1]) < 1e-12, f'{e2:.6g}')
    # zero correlation of the extra spin
    Tm = np.zeros((V, V)); Ca = np.zeros((V, V))
    for z in range(V):
        b = 1 << z; sz = ((II & b) > 0).astype(float) - ((JJ & b) > 0); u = np.nonzero(II & b)[0]
        tgt = ix[II[u] ^ b, JJ[u] | b]; sg = sp.low[z][II[u]] * sp.par[II[u] ^ b] * sp.low[z][JJ[u]]
        for f, T in ((eta, Tm), (a, Ca)):
            for x in range(V): T[x, z] = (sz * (abs(f[0, x]) ** 2 - abs(f[1, x]) ** 2)).sum() + 4 * np.vdot(f[0, x][tgt], sg * f[1, x][u]).real
    nx = (abs(eta) ** 2).sum((0, 2)); off = abs(Tm - np.diag(np.diag(Tm))).max()
    line('extra spin: -3 with its site, 0 with all others', abs(np.diag(Tm) + 3 * nx).max() < 1e-12 and off < 1e-12, f'off-site at most {off:.1e}')
    line('control: spin taken from a single site is correlated with other sites', abs(Ca).max() > 1e-4 * W, f'largest value {abs(Ca).max() / W:.1e}')
    # momenta
    u_p = np.ones(nP)
    for (th, A, B), p in zip(modes, labels): u_p[p] = min(u_p[p], abs(np.cos(th))); u_p[minus[p]] = min(u_p[minus[p]], abs(np.cos(th)))
    S = [p for p in range(nP) if u_p[p] < 1e-9]; e = min([u_p[p] for p in range(nP) if p not in S] or [1]); wS = len(S) / nP
    def four(f, p): return [sum(ph[p][y].conj() * f[s, y] for y in range(V) if orb[y] == o) for s in (0, 1) for o in range(norb)]
    eS = sum(float((abs(v) ** 2).sum()) for p in S for v in four(eta, p))
    Q = sum((np.outer(ph[p], ph[p].conj()) * (np.array(orb)[:, None] == np.array(orb)[None]) for p in S), np.zeros((V, V), complex)); m = mu(V, Q) if S else 0.0
    C = 1 / (e * e * (1 - m)) if m < 1 - 1e-7 else np.inf
    print(f"  n = {n:.4f}, W = {W:.3e}, filled share w = {wS:.3f}, norm mu = {m:.5f}, e = {e:.3f}, C = {C:.3g}, |eta|^2/(VW) = {e2 / V / W:.3g}")
    line('share of eta on filled momenta at most mu', eS <= (m + 1e-9) * e2, f'{eS / max(e2, 1e-300):.4f} <= {m:.4f}')
    line('one double site, (2)', e2 <= C * (2 - n) * V * W, f'{e2 / V / W:.3g} <= {C * (2 - n):.3g}')
    line('recursion (4) for all j', all((j + 1) * w[j + 1] <= C * V * (2 * w[j] + (w[j - 1] if j else 0)) * (1 + 1e-9) + 1e-14 for j in range(V)), 'weights ' + ' '.join(f'{x:.1e}' for x in w[:5]))
    line('norm bound', np.log(W) >= -(2 * C + 1) * V, f'log W / V = {np.log(W) / V:.3f} >= {-(2 * C + 1):.3g}')
    B = 0; h2 = 0; rest = 0
    for (th, A, D), p in zip(modes, labels):
        x1, x2 = np.tensordot(A.conj(), a[0], 1), np.tensordot(D.conj(), a[1], 1)
        if p in S: rest += np.vdot(x1, x1 + np.tensordot(A.conj(), eta[0], 1)) + np.vdot(x2, x2 + np.tensordot(D.conj(), eta[1], 1))
        else: B += np.tan(th) * (np.vdot(x1, np.tensordot(D, cr[1], 1)) - np.vdot(x2, np.tensordot(A, cr[0], 1))); h2 += 2 * np.tan(th) ** 2
    Bn = B / W / V; line('identity N = pair part + part on filled momenta', abs(B + rest - n * V * W) < 1e-11, f'pair part {abs(Bn):.4f} V, n = {n:.4f}')
    r = 2 * wS + np.sqrt(2 * wS * e2 / V / W); line('order inequality (3) with the true eta', abs(Bn - n) <= r + 1e-12, f'{abs(Bn - n):.4f} <= {r:.4f}')
    # largest eigenvalue, pairs of total momentum 0, up and down
    nc = V // norb; rows = {}; del a, eta, cr, x1, x2
    for x in range(V):
        for y in range(V):
            bx, by = 1 << x, 1 << y; ok = np.nonzero(((II | JJ) & bx == 0) & ((II | JJ) & by == 0))[0] if x != y else np.array([], int)
            key = REL(x, y); v = rows.setdefault(key, np.zeros(K, complex))
            if len(ok): v[ok] += sp.low[x][II[ok]] * sp.par[II[ok] | bx] * sp.low[y][JJ[ok]] * F[II[ok] | bx, JJ[ok] | by]
    rows = list(rows.values()); lam = float(np.linalg.eigvalsh(np.array([[np.vdot(a1, a2) for a2 in rows] for a1 in rows]))[-1] / nc / W); del rows
    if h2 > 0: line('largest eigenvalue from <B>', lam >= abs(B / W) ** 2 / (2 * h2) * (1 - 1e-9), f'{lam:.4f} >= {abs(B / W) ** 2 / (2 * h2):.4f}')
    if sea: line('control Fermi sea: pair part 0, n = 2w, so (3) gives nothing', abs(Bn) < 1e-12 and abs(n - 2 * wS) < 1e-12, f'"pair part >= n/2" is false: {abs(Bn):.1e} < {n / 2:.3f}; largest eigenvalue {lam:.3f}')
    # fugacity
    WN = np.bincount(num, abs(Psi) ** 2, 2 * V + 1); N = np.arange(2 * V + 1)
    if not sea:
        out = []
        for t in (0.5, 0.8):
            lo, hi = -12., 12.
            for _ in range(80):
                z = (lo + hi) / 2; q = WN * np.exp(z * (N - V)); d = (q * N).sum() / q.sum() / V; lo, hi = (z, hi) if d < t else (lo, z)
            out.append(f'n = {t}: z = {np.exp(z):.3g}')
        print('  fugacity:', ', '.join(out))
    if half is not None:  # up electrons on one half of the sites, down on the other
        sub, cls = half; A = sum(1 << y for y in range(V) if sub[y]); sel = ((II & ~A) == 0) & ((JJ & A) == 0); got = np.bincount(sp.c[II[sel]], abs(Psi[sel]) ** 2, V // 2 + 1)
        poly = np.array([1.0])
        for p, q in cls:
            up, vp, uq, vq = [f(modes[i][0]) * s for i in (p, q) for f, s in ((np.cos, 1), (np.sin, (modes[i][1][0] / ph[i][0]).real))]
            poly = np.convolve(poly, [up ** 2 * uq ** 2, (uq * vp - up * vq) ** 2 / 4])
        line('two halves: weights from the classes {p, p+Q}', abs(got - poly).max() < 1e-13, ' '.join(f'{x:.2e}' for x in poly))
    if partial:
        for g in (0.6, 0.2):
            Pg = F * g ** nd; Wg = float((abs(Pg) ** 2).sum()); Nop = sp.c[:, None] + sp.c[None, :]; ng = float((Nop * abs(Pg) ** 2).sum() / Wg / V)
            R = Nop * Pg; Bv = np.zeros_like(Pg)
            for (th, A, D), p in zip(modes, labels):
                if p not in S:
                    Bv += np.tan(th) * (sp.up(A, sp.dn(D, Pg, g), g) - sp.dn(D, sp.up(A, Pg, g), g))
                else:  # g^doubles c_p Phi, computed from Phi itself
                    R -= sp.up(A, g ** nd * annih(sp, A, F, 0), g) + sp.dn(D, g ** nd * annih(sp, D, F, 1), g)
            err = abs(R - Bv).max(); val = np.vdot(Pg, Bv).real / Wg / V; rr = np.sqrt(2 * wS * (1 + 6 * C))
            D = float((nd * abs(Pg) ** 2).sum() / Wg)
            line(f'partial projection g = {g}', err < 1e-12 and abs(val - ng) <= rr and D <= 3 * C * g * g * V, f'identity {err:.1e}; dressed pairs {val:.4f} V, n = {ng:.4f}, bound {rr:.2f}; doubles {D:.3f}')
    print(f'  time {time.time() - T0:.0f} s, peak {peak():.0f} MB', flush=True)
def annih(sp, A, f, s):
    out = np.zeros_like(f)
    for y in range(sp.V):
        I = sp.without[y]
        if s == 0: out[I] += np.conj(A[y]) * sp.low[y][I][:, None] * f[I | (1 << y)]
        else: out[:, I] += np.conj(A[y]) * sp.par[:, None] * sp.low[y][I] * f[:, I | (1 << y)]
    return out

def torus(Ls):
    R = np.array(np.meshgrid(*[np.arange(l) for l in Ls], indexing='ij')).reshape(len(Ls), -1).T; return R, 2 * np.pi * R / np.array(Ls)
def scalar(ph, minus, D, xi, mu0=0.0):
    "one orbital, singlets: u, v from gap D[p] and energy xi[p]"
    md = []
    for p in range(len(D)):
        E = np.hypot(xi[p], abs(D[p])); th = (np.pi / 2 if xi[p] < 0 else 0.0) if abs(D[p]) < 1e-12 else np.arctan2(abs(D[p]), xi[p] + E)
        md.append((th, ph[p] * (D[p] / abs(D[p]) if abs(D[p]) > 1e-12 else 1), ph[minus[p]]))
    return md

# 1. d + id on the 3 x 3 triangular torus: gap zero at 0, K, K'; certainly filled: 0
R, k = torus((3, 3)); V = 9; om = np.exp(2j * np.pi / 3)
ph = np.array([np.exp(1j * R @ q) / 3 for q in k]); mn = [int(np.argmin(abs(ph.conj() - ph[p]).sum(1))) for p in range(V)]
c = np.array([np.cos(k[:, 0]), np.cos(k[:, 1]), np.cos(k[:, 0] + k[:, 1])]); D = 0.9 * (c[0] + om * c[1] + om ** 2 * c[2]); xi = -2 * c.sum(0) + 1.0
REL = lambda x, y: tuple((R[y] - R[x]) % 3)
analyse("d + id, triangular lattice, 3 x 3", V, (V, ph, [0] * V, mn), scalar(ph, mn, D, xi), list(range(V)), partial=True)
# control: normal Fermi sea on the same lattice
analyse("CONTROL normal Fermi sea, same lattice, 3 momenta filled", V, (V, ph, [0] * V, mn), scalar(ph, mn, 0 * D, np.array([-1. if p in (0, 1, mn[1]) else 1. for p in range(V)])), list(range(V)), sea=True)

# 2. two bands, five cells: one band certainly filled at p = +-2, other amplitudes and orbitals generic (not singlets only)
V = 10; cell = np.repeat(np.arange(5), 2); orb = [0, 1] * 5
ph = np.array([np.exp(2j * np.pi * q * cell / 5) / np.sqrt(5) for q in range(5)]); mn = [(-q) % 5 for q in range(5)]; modes = []; lab = []
for q in range(5):
    Wa = np.linalg.qr(rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2)))[0]; Wb = np.linalg.qr(rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2)))[0]
    for al in range(2):
        th = np.pi / 2 if (q in (2, 3) and al == 0) else rng.uniform(0.3, 1.1)
        modes.append((th, ph[q] * Wa[orb, al], ph[mn[q]] * Wb[orb, al])); lab.append(q)
REL = lambda x, y: (orb[x], orb[y], (cell[y] - cell[x]) % 5)
analyse("two bands, five cells", V, (5, ph, orb, mn), modes, lab)

# 3. extended s-wave with a closed curve of zeros cos p1 + cos p2 = 1/2 inside the sea; ten-site square cluster, shifts (3,1), (-1,3)
V = 10; pt = {}
for X in range(-9, 10):
    for Y in range(-9, 10): pt.setdefault((X - 3 * Y) % 10, (X, Y))
sites = np.array([pt[i] for i in range(10)]); kk = 2 * np.pi / 10 * np.array([(q, -3 * q) for q in range(10)])
ph = np.array([np.exp(1j * sites @ q) / np.sqrt(10) for q in kk]); mn = [(-q) % 10 for q in range(10)]
D = 1.2 * (np.cos(kk).sum(1) - 0.5); xi = -np.cos(kk).sum(1) + 0.1
REL = lambda x, y: (y - x) % 10
analyse("curved node line, ten-site square cluster", V, (10, ph, [0] * 10, mn), scalar(ph, mn, D, xi), list(range(10)), half=([(a + b) % 2 == 0 for a, b in sites], [(q, q + 5) for q in range(5)]))

# 4. the threshold |S| = V/2 and controls for the norm
print("norm of Q PP Q")
def ring(V, S): f = np.exp(2j * np.pi * np.outer(np.arange(V), S) / V) / np.sqrt(V); return f @ f.conj().T
v = mu(8, ring(8, [0])); line('one momentum: 1/2 + 1/(2V)', abs(v - 0.5625) < 1e-8, f'{v:.6f}')
t = [(7, [0, 1, 3]), (7, [0, 1, 2, 4]), (8, [0, 1, 4, 5]), (8, [0, 1, 2, 3]), (8, [0, 1, 2, 4, 6]), (9, [0, 1, 2, 8]), (9, [0, 1, 2, 5, 8])]
for V, S in t: v = mu(V, ring(V, S)); line(f'ring {V}, S = {S}', (abs(v - 1) < 1e-7) == (2 * len(S) > V), f'{v:.6f}, 2|S| {">" if 2 * len(S) > V else "<="} V')
v = 1 - mu(9, ring(9, [0, 1, 8])); line('ring 9, S = 0,+-1: gap against 1/(4 kappa^2), kappa = 9/2', v >= 1 / 81, f'{v:.4f} >= {1 / 81:.4f}')
# spinless control: "extra spin up, site down" is a product, not a singlet; one momentum is enough for norm 1
f = np.exp(2j * np.pi * np.arange(8) * 3 / 8) / np.sqrt(8); line('CONTROL no spin: product projection, one momentum', abs(np.vdot(f, ring(8, [3]) @ f) - 1) < 1e-12, 'norm 1: the lemma is false without the singlet')
# 5. copper-oxide state, any Fermi sea: weight of the half-filled configurations on two sublattices, periodic x antiperiodic
worst = 9
for L in (4, 6, 8, 12):
    for trial in range(40):
        a = rng.normal(size=5) * 2; f = lambda p, q: a[0] + a[1] * (np.cos(p) + np.cos(q)) + a[2] * np.cos(p) * np.cos(q) + a[3] * (np.cos(2 * p) + np.cos(2 * q)) + a[4] * np.cos(p + 2 * q)
        p, q = np.meshgrid(2 * np.pi * np.arange(L) / L, 2 * np.pi * (np.arange(L) + .5) / L, indexing='ij'); D = 10 ** rng.uniform(-1.5, 1)
        def uv(p, q): d = D * (np.cos(p) - np.cos(q)); E = np.hypot(f(p, q), d); return np.sqrt(np.maximum(0, (E + f(p, q)) / 2 / E)), np.sign(d) * np.sqrt(np.maximum(0, (E - f(p, q)) / 2 / E)), E
        u1, v1, E1 = uv(p, q); u2, v2, E2 = uv(p + np.pi, q + np.pi); chi = abs(u2 * v1 - u1 * v2); Em = max(E1.max(), E2.max())
        if L == 4 and trial == 0:  # the same number from the pair matrix itself
            x, y = np.divmod(np.arange(16), 4); r = np.array([[(v1 / u1 * np.exp(1j * (p * (x[i] - x[j]) + q * (y[i] - y[j])))).sum() / 16 for j in range(16) if (x[j] + y[j]) % 2] for i in range(16) if (x[i] + y[i]) % 2 == 0])
            line('pair matrix between the halves', abs(np.linalg.slogdet(r)[1] + np.log(u1).sum() - np.log(chi / 2).sum() / 1) < 1e-8 or abs(2 * np.linalg.slogdet(r)[1] + 2 * np.log(u1).sum() - np.log(chi / 2).sum()) < 1e-8, f'log weight {np.log(chi / 2).sum():.6f}')
        worst = min(worst, (np.log(chi / 2).sum() - L * L * np.log(np.sqrt(3) * D / 8 / Em) - 2 * L * np.log(2)) / L ** 2)
line('weight at least 4^L (sqrt3 Delta/(8 Emax))^V, 160 random energies', worst >= -1e-9, f'smallest excess per site {worst:.3f}')
# 6. tail of the sine window, one dimension, N = {0}: R = M rho
for M, Rr in ((40, 16), (200, 30), (200, 100)):
    b = np.arange(M); kw = np.sqrt(2 / M) * np.sin(np.pi * b / M); rho = Rr / M; q = 2 * np.pi * np.arange(M) / M; dq = np.minimum(q, 2 * np.pi - q); far = q[dq > rho]
    t = max(float((abs(np.exp(-1j * np.outer(far - p, b)) @ kw) ** 2).sum() / M) for p in np.linspace(-rho / 2, rho / 2, 41))
    line(f'window tail M = {M}, R = {Rr}', t <= np.pi ** 4 / Rr ** 2 and abs((kw ** 2).sum() - 1) < 1e-12, f'{t:.2e} <= {np.pi ** 4 / Rr ** 2:.2e}')
print('ALL PASSED' if not BAD else 'FAILED: ' + '; '.join(BAD)); print(f'time {time.time() - T0:.0f} s, peak {peak():.0f} MB'); sys.exit(bool(BAD))
