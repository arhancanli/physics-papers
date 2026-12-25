"""Finite identities of Sections 2, 3 and 6 on random SU(3) fields (floating point; this does not verify the proofs).
Staggered operator on the torus 4 x 4 x 2 x 2, antiperiodic in axis 0. Usage: python su3_identities.py [seed]"""
import itertools, sys
import numpy as np
np.seterr(all="ignore")                    # some BLAS libraries raise spurious floating point flags
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
dims = (4, 4, 2, 2); N = dims[0]; m = 0.17
sites = list(itertools.product(*map(range, dims))); ix = {s: i for i, s in enumerate(sites)}
ns = len(sites) // N; d = 3 * ns; tot = 3 * len(sites); res = []
def rec(name, err): res.append((name, float(err)))
def su3():
    q, r = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
    q = q * (np.diag(r) / abs(np.diag(r))); return q / np.linalg.det(q) ** (1 / 3)
def sh(s, mu, k): l = list(s); l[mu] = (l[mu] + k) % dims[mu]; return tuple(l)
def field(): return {(s, mu): su3() for s in sites for mu in range(4)}
def eta(s, mu, order=(0, 1, 2, 3)): return (-1) ** sum(s[nu] for nu in order[:order.index(mu)])
def T(U, mu, order=(0, 1, 2, 3)):          # eta_mu(n) U_mu(n) delta(n', n+mu), sign -1 on the closing link of axis 0
    M = np.zeros((tot, tot), complex)
    for s in sites:
        y = sh(s, mu, 1); a, b = 3 * ix[s], 3 * ix[y]
        M[a:a+3, b:b+3] += eta(s, mu, order) * (-1 if mu == 0 and s[0] == N - 1 else 1) * U[s, mu]
    return M
def Dop(U, order=(0, 1, 2, 3)):
    M = sum(T(U, mu, order) for mu in range(4)); return (M - M.conj().T) / 2
def ld(A): s, l = np.linalg.slogdet(A); return s, l
def ratio(A, B): (s, l), (u, v) = ld(A), ld(B); return s / u * np.exp(l - v)
def nrm(A): return np.linalg.norm(A, 2)
U = field(); D = Dop(U); One = np.eye(tot)
rec("D anti-Hermitian, norm at most 4", abs(D + D.conj().T).max() + max(0., nrm(D) - 4))
rec("determinant does not depend on the order of the axes in the phases",
    max(abs(ratio(Dop(U, o) + m * One, D + m * One) - 1) for o in ((1, 0, 2, 3), (3, 2, 1, 0), (1, 2, 3, 0))))
# --- one-step matrices
xs = [s[1:] for s in sites[:ns]]; eps = np.kron(np.diag([(-1.) ** sum(x) for x in xs]), np.eye(3)).astype(complex)
def Dsp(U, t):
    M = np.zeros((d, d), complex)
    for a, x in enumerate(xs):
        for j in (1, 2, 3):
            b = ix[(0,) + sh((t,) + x, j, 1)[1:]]; h = .5 * (-1) ** sum(x[:j-1]) * U[(t,) + x, j]
            M[3*a:3*a+3, 3*b:3*b+3] += h; M[3*b:3*b+3, 3*a:3*a+3] -= h.conj().T
    return M
Z = np.zeros((d, d))
def Q(U, t): return np.block([[-2 * eps @ (m * np.eye(d) + Dsp(U, t)), eps], [eps, Z]])
def V(U, t):
    M = np.zeros((d, d), complex)
    for a, x in enumerate(xs): M[3*a:3*a+3, 3*a:3*a+3] = U[(t % N,) + x, 0]
    return np.kron(np.eye(2), M)
I2 = np.eye(2 * d); g0 = np.block([[Z, eps], [-eps, Z]])
def Mon(U, K={}):                          # product of V_t^* K_t Q(U_t), later times to the left
    A = I2.astype(complex)
    for t in range(N): A = V(U, t).conj().T @ (K.get(t, I2)) @ Q(U, t) @ A
    return A
M0 = Mon(U); (s1, l1), (s2, l2) = ld(D + m * One), ld(I2 + M0)
rec("det(D+m) = 2^(-3 N |slice|) det(1+Mon)", abs(s1 / s2 * np.exp(l1 - l2 + d * N * np.log(2)) - 1))
Qs = [Q(U, t) for t in range(N)]
rec("Q Hermitian", max(abs(q - q.conj().T).max() for q in Qs))
rec("g Q g^-1 = -Q^-1", max(abs(g0 @ q @ np.linalg.inv(g0) + np.linalg.inv(q)).max() for q in Qs))
rec("Q^-1 has blocks 0, eps, eps, 2 M eps", max(abs(np.linalg.inv(Qs[t]) - np.block([[Z, eps], [eps, 2 * (m * np.eye(d) + Dsp(U, t)) @ eps]])).max() for t in range(N)))
def loc(k=5, a=.6):
    K = I2.astype(complex).copy(); w = rng.choice(2 * d, k, replace=False)
    K[np.ix_(w, w)] += a * (rng.normal(size=(k, k)) + 1j * rng.normal(size=(k, k))); return K
Ks = {0: loc(), 2: loc()}; sharp = lambda K: g0 @ K.conj().T @ np.linalg.inv(g0)
lhs = np.conj(ratio(I2 + Mon(U, Ks), I2 + M0))
rhs = np.prod([np.linalg.det(sharp(K)) for K in Ks.values()]) * ratio(I2 + Mon(U, {t: np.linalg.inv(sharp(K)) for t, K in Ks.items()}), I2 + M0)
rec("(3.12) complex conjugation, two insertions", abs(lhs - rhs) / abs(lhs))
# --- covariance G = 1 - (1-S)^-1 on all steps, its norm and det(1+G kappa)
S = np.zeros((2 * d * N, 2 * d * N), complex)
for t in range(N):
    u = (t + 1) % N; S[2*d*u:2*d*(u+1), 2*d*t:2*d*(t+1)] = (-1 if u == 0 else 1) * Q(U, u) @ V(U, t).conj().T
G = np.eye(2 * d * N) - np.linalg.inv(np.eye(2 * d * N) - S); kap = np.zeros_like(S)
for t, K in Ks.items(): kap[2*d*t:2*d*(t+1), 2*d*t:2*d*(t+1)] = K - I2
rec("(3.9) insertions = det(1 + G kappa)", abs(ratio(np.eye(len(S)) + G @ kap, np.eye(len(S))) - np.conj(lhs)) / abs(lhs))
rec("norm of G at most 1 + 1/m (excess)", max(0., nrm(G) - 1 - 1 / m)); print(f"norm of G {nrm(G):.3f}, bound {1+1/m:.3f}")
# --- temporal gauge: reflection about the middle of step (0,1), change of links in slice b
W = dict(U)
for s in sites: W[s, 0] = np.eye(3, dtype=complex)
def base(U, K):                            # Q(U_0) Q(U_-1) ... Q(U_1) K : based at the middle of step (0,1)
    A = K.astype(complex)
    for t in range(1, N + 1): A = Q(U, t % N) @ A
    return A
def ev(U, K): return ratio(I2 + base(U, K), I2 + base(U, I2))
def refl(U, ax, c):                        # n_ax -> c - n_ax, c = 0 (sites) or 1 (middles of steps)
    r = lambda s: tuple((c - v) % dims[i] if i == ax else v for i, v in enumerate(s))
    return {(s, mu): (U[sh(r(s), ax, -1), ax].conj().T if mu == ax else U[r(s), mu]) for s in sites for mu in range(4)}, r
K = loc(); rec("(3.13) reflection of a quark insertion", abs(ev(refl(W, 0, 1)[0], K) - np.conj(ev(W, K.conj().T))) / abs(ev(W, K)))
for b in (1, 2, 3):
    Wu = dict(W)
    for _ in range(3): Wu[(b,) + xs[rng.integers(ns)], int(rng.integers(1, 4))] = su3()
    R = I2.astype(complex)
    for t in range(1, b): R = Q(W, t) @ R
    Kb = np.linalg.solve(Q(W, b) @ R, Q(Wu, b) @ R)
    dr = ratio(I2 + base(Wu, I2), I2 + base(W, I2)); D1 = ratio(Dop(Wu) + m * One, Dop(W) + m * One)
    rec(f"(3.14) changed links in slice {b}: determinant and insertion", abs(dr / D1 - 1) + abs(dr * ev(Wu, K) / ev(W, Kb @ K) - 1))
# --- reflections of the quark operator and odd observables, all axes, about sites and middles
def Gam5(U):
    Ga = [(lambda A: (A + A.conj().T) / 2)(T(U, mu)) for mu in range(4)]; X = 0
    for p in itertools.permutations(range(4)):
        X = X + np.linalg.det(np.eye(4)[list(p)]) * Ga[p[0]] @ Ga[p[1]] @ Ga[p[2]] @ Ga[p[3]]
    return X / 24
def P5(U): A = Gam5(U) @ np.linalg.inv(Dop(U) + m * One); return np.array([np.trace(A[3*i:3*i+3, 3*i:3*i+3]) for i in range(len(sites))])
def leaf(U, s, mu, nu, a, b):
    A = np.eye(3, dtype=complex); p = s
    for ax, k in ([(mu, a), (nu, b), (mu, -a), (nu, -b)] if a * b > 0 else [(nu, b), (mu, a), (nu, -b), (mu, -a)]):
        A = A @ (U[p, ax] if k > 0 else U[sh(p, ax, -1), ax].conj().T); p = sh(p, ax, k)
    return A
def F(U, s, mu, nu):
    A = sum(leaf(U, s, mu, nu, a, b) for a in (1, -1) for b in (1, -1)); A = (A - A.conj().T) / 8; return A - np.trace(A) / 3 * np.eye(3)
def clover(U): return np.array([sum(np.trace(F(U, s, 0, i) @ F(U, s, j, k)).real for i, j, k in ((1, 2, 3), (2, 3, 1), (3, 1, 2))) for s in sites])
p5, cl = P5(U), clover(U); e1 = e2 = e3 = 0
for ax in range(4):
    for c in (0, 1):
        UR, r = refl(U, ax, c); perm = np.array([ix[r(s)] for s in sites]); PM = np.zeros((tot, tot))
        for s in sites:
            sg = (-1) ** (s[ax] + (sum(s[ax+1:]) if c else 0))
            if ax == 0 and (s[0] == 0 or (c == 1 and s[0] == 1)): sg = -sg     # moves the antiperiodic closing link
            PM[3*ix[s]:3*ix[s]+3, 3*ix[r(s)]:3*ix[r(s)]+3] = sg * np.eye(3)
        e1 = max(e1, abs(Dop(UR) - PM @ D @ PM.T).max()); e2 = max(e2, abs(P5(UR) + p5[perm]).max() / abs(p5).max()); e3 = max(e3, abs(clover(UR) + cl[perm]).max() / abs(cl).max())
rec("(2.2) D(RU) = R D(U) R^-1, 4 axes, two kinds of reflections", e1)
rec("taste singlet pseudoscalar density is odd under each of them", e2); rec("clover density is odd under each of them", e3)
print(f"size of the odd densities on this field: pseudoscalar {abs(p5).max():.2e}, clover {abs(cl).max():.2e}")
for a, b in res: print(f"{a}: {b:.1e}")
bad = [a for a, b in res if not b < 1e-8]
print("RESULT ok" if not bad else "RESULT FAIL " + "; ".join(bad))
