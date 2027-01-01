# Electrons with spin 1/2: exchange Hamiltonians with free couplings, and the second order in the force.
# Floating point; no part of a proof. Cases marked "control" must fail. Needs numpy and scipy.
import itertools, resource, sys
import numpy as np
from scipy.linalg import eigh
ok = True
def check(name, cond):
    global ok; ok &= bool(cond); print("   ", "pass" if cond else "FAILED", "|", name)
def peak():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return m / 1e6 if sys.platform == "darwin" else m / 1e3
rng = np.random.default_rng(11)

print("1. H_A = sum K_ij P_ij on n spins, random K: all multiplets; smallest distance of pair sums; weights m; singlets")
def swap(n, i, j):
    s = np.arange(2**n); b = ((s >> i) ^ (s >> j)) & 1; return s ^ ((b << i) | (b << j))
def multiplets(n, K):                     # highest weight states: S_z = s and S_+ psi = 0
    N = 2**n; H = np.zeros((N, N)); S2 = np.eye(N) * (.75 * n)
    for i, j in itertools.combinations(range(n), 2):
        P = np.zeros((N, N)); P[swap(n, i, j), np.arange(N)] = 1; H += K[i, j] * P; S2 += P - .5 * np.eye(N)
    sz = np.array([[.5 - ((s >> i) & 1) for s in range(N)] for i in range(n)]); tot = sz.sum(0); out = []
    for s in sorted({abs(t) for t in tot}):
        I = np.where(tot == s)[0]; w, c = np.linalg.eigh(H[np.ix_(I, I)] + 1000 * S2[np.ix_(I, I)]); g = np.abs(w - 1000 * s * (s + 1)) < 400
        for e, v in zip(w[g] - 1000 * s * (s + 1), c[:, g].T):
            psi = np.zeros(N); psi[I] = v; m = (sz * psi**2).sum(1) / s if s else None; chi = None
            if not s: B = sz * psi; chi = B @ np.linalg.pinv(H - e * np.eye(N), rcond=1e-10) @ B.T
            out.append((e, s, m, chi))
    return out
def pairdist(E): L = len(E); return np.diff(np.sort([E[a] + E[b] for a in range(L) for b in range(a, L)])).min() if L > 1 else np.inf
K = rng.uniform(-1, 1, (8, 8)); K = (K + K.T) / 2; table = {2: 2, 3: 3, 4: 6, 5: 10, 6: 20}
for n in range(2, 7):
    R = multiplets(n, K); D = pairdist([r[0] for r in R]); dm = min([abs(a[2] - b[2]).max() for a, b in itertools.combinations(R, 2) if a[1] == b[1] > 0] + [np.inf]); dc = min([abs(a[3] - b[3]).max() for a, b in itertools.combinations(R, 2) if a[1] == b[1] == 0] + [np.inf])
    print("  %d spins, %2d multiplets: pair sums %.1e, different m %.2e, different chi of singlets %.2e" % (n, len(R), D, dm, dc))
    check("number of multiplets, all distances positive", len(R) == table[n] and D > 1e-6 and dm > 1e-3 and dc > 1e-3)
D = pairdist([r[0] for r in multiplets(4, 0 * K + 1)]); print("  control, 4 spins with equal couplings: pair sums %.1e" % D); check("equal couplings: distance 0", D < 1e-9)
# one weak spin: the first order delta*sum k_j(1/2+2 m_j t) and the second order -3 delta^2 k.chi k
n = 4; K = np.array([[0, 1, .3, -.4], [1, 0, .6, .2], [.3, .6, 0, -.9], [-.4, .2, -.9, 0]]); R = multiplets(n, K); k = np.array([.7, -.5, .9, .4]); worst = 0
for dl in (2e-3, 1e-3):
    K2 = np.zeros((5, 5)); K2[:4, :4] = K[:4, :4]; K2[:4, 4] = K2[4, :4] = dl * k; E = np.sort([r[0] for r in multiplets(5, K2)]); F = []
    for e, s, m, chi in R:
        if s: F += [e + dl * (k.sum() / 2 + 2 * k @ m * t) for t in (s / 2, -(s + 1) / 2)]
        else: F.append(e + dl * k.sum() / 2 - 3 * dl**2 * k @ chi @ k); sing = (F[-1], E[np.argmin(abs(E - F[-1]))]); print("  weak fifth spin, delta %.0e: singlet level minus formula %.1e (second-order term %.1e)" % (dl, sing[1] - F[-1], -3 * dl**2 * k @ chi @ k)); check("third order only", abs(sing[1] - F[-1]) < .1 * abs(3 * dl**2 * k @ chi @ k))
    err = abs(np.sort(F) - E).max() / dl**2; worst = max(worst, err)
print("  all levels: |level - formula| / delta^2 at most %.2f" % worst); check("first order right", worst < 30)

print("2. Four electrons on a line with a weak force t*P, closed shells: the same singly occupied pair {2,3} over 0^2 or over 1^2")
x = np.linspace(-9, 9, 145); dx = x[1] - x[0]; d = np.subtract.outer(np.arange(145), np.arange(145))
T = np.where(d == 0, np.pi**2 / 6, (-1.0)**d / np.where(d == 0, 1, d)**2) / dx**2
U = x * x / 2 + .9 * np.exp(-(x - .8)**2) - 1.1 * np.exp(-2 * (x + 1.1)**2) + .5 * np.exp(-(x - 2)**2)
M = 8; e, c = eigh(T + np.diag(U), subset_by_index=[0, M - 1]); v = 2 * np.exp(-np.subtract.outer(x, x)**2 / .98)
P = list(itertools.combinations(range(M), 2)); ip = {p: n for n, p in enumerate(P)}; nP = len(P)
rho = np.einsum("xa,xb->abx", c, c); g = np.einsum("abx,xy,cdy->abcd", rho, v, rho, optimize=True)
hop = np.zeros((M, M, nP, nP))            # a*_a a_b on two electrons of one spin
for n, t in enumerate(P):
    for b in t:
        i = t.index(b); r = t[1 - i]
        for a in range(M):
            if a != r: u = tuple(sorted((a, r))); hop[a, b, ip[u], n] += (-1)**(i + u.index(a))
same = np.array([[g[a, b2, c2, d2] - g[a, d2, c2, b2] for (b2, d2) in P] for (a, c2) in P])
w, O = np.linalg.eigh(g.reshape(M * M, M * M)); V = np.kron(same, np.eye(nP)) + np.kron(np.eye(nP), same)
for z, o in zip(w, O.T):
    if abs(z) > 1e-13: h = np.einsum("ab,abij->ij", o.reshape(M, M), hop); V += z * np.kron(h, h)
E0 = np.array([sum(e[i] for i in p) for p in P]); E0 = np.add.outer(E0, E0).ravel(); ex = np.arange(nP * nP).reshape(nP, nP).T.ravel()
def sector(sg):                           # exchange of the two spin species: + even total spin, - odd
    I = np.arange(nP * nP); keep = I < ex if sg < 0 else I <= ex; I = I[keep]; J = ex[I]; f = np.where(I == J, .5, np.sqrt(.5))
    return I, J, f, f[:, None] * (V[np.ix_(I, I)] + sg * V[np.ix_(I, J)] + sg * V[np.ix_(J, I)] + V[np.ix_(J, J)]) * f
secs = {1: sector(1), -1: sector(-1)}
def state(sg, closed, pair):              # index of closed^2 pair, singlet (+) or triplet (-)
    a = ip[tuple(sorted((closed, pair[0])))] * nP + ip[tuple(sorted((closed, pair[1])))]; I = secs[sg][0]; return int(np.where(I == min(a, ex[a]))[0][0])
def gap(t, closed, pair):                 # E(singlet) - E(triplet)
    r = []
    for sg in (1, -1):
        I, J, f, W = secs[sg]; n = state(sg, closed, pair); q, C = eigh(np.diag(E0[I]) + t * W, subset_by_index=[0, 130]); r.append(q[np.argmax(abs(C[n]))])
    return r[0] - r[1]
def second(closed, pair):
    r = []
    for sg in (1, -1):
        I, J, f, W = secs[sg]; n = state(sg, closed, pair); m = np.arange(len(I)) != n; r.append(-(W[m, n]**2 / (E0[I][m] - E0[I][n])).sum())
    return r[0] - r[1]
K_ = lambda i, j: g[i, j, i, j]; A = (2, 3); z = []
for t in (.04, .02, .01): a, b = gap(t, 0, A), gap(t, 1, A); z.append((a - b) / t**2); print("  t=%.2f  first order of both gaps %.5f %.5f (2K = %.5f)   difference / t^2 = %.5f" % (t, a / t, b / t, 2 * K_(2, 3), z[-1]))
D = second(0, A) - second(1, A); print("  extrapolated %.5f, second-order sum D = %.5f" % (2 * z[2] - z[1], D)); check("first order cancels, second order is D and not 0", abs(2 * z[2] - z[1] - D) < .03 * abs(D) and abs(D) > 1e-3)
t = 1e-4; a = (gap(t, 0, (2, 3)) - gap(t, 0, (2, 4))) / t; print("  control, different singly occupied pairs {2,3}, {2,4}: difference / t = %.4f, 2K_23 - 2K_24 = %.4f" % (a, 2 * K_(2, 3) - 2 * K_(2, 4))); check("does not cancel at first order", abs(a) > .01 and abs(a - 2 * K_(2, 3) + 2 * K_(2, 4)) < .05 * abs(a))

print("3. Residues at the moving pole, triplet r_T and singlet r_S, from matrix elements with true determinants")
def el(sg, m, n): return secs[sg][3][m, n]
i, j, k, l = 2, 3, 1, 5; q = lambda a, b, c_, d_: g[a, b, c_, d_]
rT, rS = [el(s, state(s, k, (i, l)), state(s, i, (k, j)))**2 for s in (-1, 1)]; D1, X1 = q(i, k, j, l), q(j, k, i, l)   # i^2 j k -> k^2 i l
print("  i^2 j k -> k^2 i l: r_T %.6f = D^2 %.6f, r_S %.6f = (D-2X)^2 %.6f" % (rT, D1**2, rS, (D1 - 2 * X1)**2)); check("formula", abs(rT - D1**2) + abs(rS - (D1 - 2 * X1)**2) < 1e-10)
i, k, j, l, o = 1, 2, 3, 5, 0
rT, rS = [el(s, state(s, o, (i, l)), state(s, o, (k, j)))**2 for s in (-1, 1)]; D2, X2 = q(i, j, k, l), q(i, k, j, l)
print("  j k -> i l:         r_T %.6f = (D-X)^2 %.6f, r_S %.6f = (D+X)^2 %.6f" % (rT, (D2 - X2)**2, rS, (D2 + X2)**2)); check("formula", abs(rT - (D2 - X2)**2) + abs(rS - (D2 + X2)**2) < 1e-10)

print("4. Exchange integral of two wells at distance R on a line, P = |y|^(1/2): decay rate of |K_12| against 2 sqrt(2 kappa) of the shallower well")
xx = np.linspace(-16, 16, 401); h = xx[1] - xx[0]; d = np.subtract.outer(np.arange(401), np.arange(401)); T = np.where(d == 0, np.pi**2 / 6, (-1.0)**d / np.where(d == 0, 1, d)**2) / h**2; val = []
PP = np.sqrt(abs(np.subtract.outer(xx, xx)))
for R in (7, 9, 11):
    w, C = eigh(T + np.diag(-3.2 * np.exp(-(xx + R / 2)**2 / .5) - 2.0 * np.exp(-(xx - R / 2)**2 / .5)), subset_by_index=[0, 1]); p = C[:, 0] * C[:, 1]; val.append(p @ PP @ p)
rate = -np.diff(np.log(np.abs(val))) / 2; pred = 2 * np.sqrt(-2 * w[1]); print("  levels %.4f %.4f, K_12 = %.2e %.2e %.2e, rates %.4f %.4f, predicted %.4f" % (*w, *val, *rate, pred)); check("rate within 3 per cent, K_12 not 0", abs(rate[1] / pred - 1) < .03)
print("peak %d MB |" % peak(), "ALL PASSED" if ok else "SOMETHING FAILED"); sys.exit(0 if ok else 1)
