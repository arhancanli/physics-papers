"""The three perturbation rounds of the paper on a few sites, by exact diagonalisation (floating point; no proof uses it).
A: one triangle of the star model with its chirality qubit, seven qubits and three spins: terms with Y from X and Z only.
B: two strings whose swaps share a spin, eight mediators, with the counterterm.
C: four spins in place of a qubit: chirality of three of them = Y; the two kinds of links; all couplings >= 0.
Controls that must fail: wrong strength in A; no counterterm in B; no direct bond in C; a field on an operator that is even under time reversal must not choose a chirality."""
import itertools, resource, sys
import numpy as np
bad = 0
def check(name, ok, *info):
    global bad; bad += not ok; print("ok  " if ok else "BAD ", name, *info, flush=True)
def memory():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (2**20 if sys.platform == "darwin" else 2**10)
    if m > 280: sys.exit("BAD: above 280 MB")
    return m
I2, X, Y, Z = np.eye(2), np.array([[0., 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1., -1])
def chain(ops): 
    o = np.ones((1, 1))
    for a in ops: o = np.kron(o, a)
    return o
def spins(n, up):
    st = [sum(1 << i for i in c) for c in itertools.combinations(range(n), up)]; ix = {s: i for i, s in enumerate(st)}
    def swap(j, k):
        W = np.zeros((len(st),) * 2)
        for s in st: b = (s >> j ^ s >> k) & 1; W[ix[s ^ b << j ^ b << k], ix[s]] = 1
        return W
    return len(st), swap
# ------------------------------------------------------------------ round A
ns, swap = spins(3, 2); q = 7                                   # qubits: 0,1,2 orbitals, 3 chirality qubit, 4,5,6 mediators
def op(W, n, **letters):                                         # W on the spins, letters q0=X, ...
    M = [I2] * n
    for k, v in letters.items(): M[int(k[1:])] = v
    return np.kron(np.eye(ns) if W is None else W, chain(M))
P12, P23, P31 = swap(0, 1), swap(1, 2), swap(2, 0); one = np.eye(ns)
def target(n):                                                   # H_o of one triangle; sites 0,1,2 have outer colours 1,2,3
    H1 = op(2 * P12 - one, n, q0=Z, q1=Z) + op(2 * P23 - one, n, q1=X, q2=X)
    YY = np.real(op(None, n, q0=Y, q2=Y)); YYP = np.real(op(P31, n, q0=Y, q2=Y)); ch = np.real(op(None, n, q3=Y, q0=X, q1=Y, q2=Z))
    return H1, H1 + 2 * YYP - YY + .5 * (np.eye(len(YY)) - ch)
H1s, Ho = target(4)
def levels(l, gfac=1.0, odd=0.0, even=0.0):
    H1, _ = target(q); K = sum(op(None, q, **{"q%d" % m: (I2 - Z) / 2}) for m in (4, 5, 6))
    S = [(4, 2.0, op(P31, q, q0=X, q2=X), op(None, q, q0=Z, q2=Z)), (5, -1.0, op(None, q, q0=X, q2=X), op(None, q, q0=Z, q2=Z)),
         (6, -0.5, op(None, q, q3=X, q1=X, q0=X), op(None, q, q3=Z, q1=Z, q2=Z))]
    V, c0 = 0, 0
    for m, c, A, B in S:                                         # string = theta A B with theta = -1, coefficient c = 2 eps theta g^2
        eps, g = -np.sign(c), np.sqrt(abs(c) / 2); V = V + g * gfac * op(None, q, **{"q%d" % m: X}) @ (A - eps * B); c0 += 2 * g * g * gfac**2
    H = K + l * V + l * l * (H1 + even * op(None, q, q3=Z) + .5 * np.eye(len(K)))
    if odd: H = H + l * l * odd * op(None, q, q3=Y)
    e, v = np.linalg.eigh(H); n = len(Ho); return e[:n] / l**2 + c0, v[:, :n]
eo = np.linalg.eigvalsh(Ho); d0 = int((eo < eo[0] + 1e-9).sum()); err = []
for l in (.08, .04, .02): e, v = levels(l); err.append(abs(e - eo).max())
check("A: 48 low levels = levels of the triangle with both chiralities, error ~ l^2", err[2] < .02 and 3.5 < err[0] / err[1] < 4.5 and 3.7 < err[1] / err[2] < 4.3, "errors %.4f %.4f %.4f" % tuple(err))
ew, _ = levels(.05, 1.1); check("   control: gadget strength 10 per cent too large fails", abs(ew - ew[0] - eo + eo[0]).max() > .1, "error %.2f" % abs(ew - ew[0] - eo + eo[0]).max())
G = v[:, :d0]; w = np.linalg.eigvalsh(G.conj().T @ op(None, q, q3=Y) @ G)
check("A: the chirality qubit has the values +m and -m, equally often, on the %d lowest states" % d0, (w > 0).sum() == d0 // 2 and abs(abs(w) - 1).max() < .02, "m between %.5f and %.5f" % (abs(w).min(), abs(w).max()))
def bottom(e, tol=.05): return int((e < e[0] + tol).sum())
b = .2; n1, n2, n3 = bottom(levels(.05, odd=-b)[0]), bottom(levels(.05, odd=b)[0]), bottom(levels(.05, even=b)[0])
check("A: a field of either sign on the chirality keeps half of them", n1 == n2 == d0 // 2, n1, n2, "of", d0)
check("   control: a field on Z, even under time reversal, keeps both chiralities", n3 == d0, n3, "of", d0)
del G, v; memory()
# ------------------------------------------------------------------ round B
def roundB(l, hc):
    ns, swap = spins(3, 2); m = 9; P = [swap(0, 1), swap(1, 2), swap(0, 2)]; g = [.9, .7]; kap = [1, -1]
    def kr(W, **le):
        M = [I2] * m
        for k, v in le.items(): M[int(k[1:])] = v
        return np.kron(W, chain(M))
    o = np.eye(ns); N = ns * 2**m; H = np.zeros((N, N)); a = 1
    dm = np.zeros(2**m)
    for i in range(1, m): dm += chain([np.array([1., 1])[None, :] if j != i else np.array([0., 1])[None, :] for j in range(m)])[0]
    H += np.diag(np.tile(dm, ns))
    for t, L in enumerate((X, Z)):                               # string t: letters L on qubit 0, swap P[t], 1, 1
        for e in itertools.product((1, -1), repeat=3):
            e = e + (1,)
            if np.prod(e) != kap[t]: continue
            H += l * g[t] * (e[0] * kr(o, **{"q%d" % a: X, "q0": L}) + e[1] * kr(P[t], **{"q%d" % a: X}) + (e[2] + e[3]) * kr(o, **{"q%d" % a: X})); a += 1
    H += l**4 * hc * 8 * g[0]**2 * g[1]**2 * np.kron(sum(P), np.eye(2**m))
    e = np.linalg.eigvalsh(H)[:2 * ns]; T = 96 * (kap[0] * g[0]**4 * np.kron(P[0], X) + kap[1] * g[1]**4 * np.kron(P[1], Z)); t = np.linalg.eigvalsh(T)
    e = (e - e.mean()) / l**4; return abs(e - t + t.mean()).max() / (t[-1] - t[0])
r = [roundB(l, 1) for l in (.06, .03, .015)]; s = [roundB(l, 0) for l in (.03, .015)]
check("B: P12 X and P23 Z at order four, relative error ~ l^2", r[2] < .01 and 3 < r[0] / r[1] < 5 and 3 < r[1] / r[2] < 5, "errors %.4f %.4f %.4f" % tuple(r))
check("   control: without the counterterm the error stays", s[1] > .02 and s[0] / s[1] < 1.3, "errors %.3f %.3f" % tuple(s)); memory()
# ------------------------------------------------------------------ round C
sg = [X / 2, Y / 2, Z / 2]
def sp(n, i, a): return chain([sg[a] if j == i else I2 for j in range(n)])
def dot(n, i, j): return sum(sp(n, i, a) @ sp(n, j, a) for a in range(3))
S = [[sp(4, i, a) for a in range(3)] for i in range(4)]; K4 = 1.5 * np.eye(16) + sum(dot(4, i, j) for i in range(4) for j in range(i))
ev, U = np.linalg.eigh(K4); U = U[:, :2]; u = np.array([[0, 1], [3**.5 / 2, -.5], [-3**.5 / 2, -.5]])   # (X,Z) components
D = [2 * U.conj().T @ (dot(4, 0, p) + np.eye(16) / 4) @ U for p in (1, 2, 3)]
_, w = np.linalg.eigh(D[0]); w = w[:, ::-1]; U = U @ w; D = [w.conj().T @ d @ w for d in D]; f = D[1][0, 1]; U = U @ np.diag([1, abs(f) / f]).conj()
if (U.conj().T @ dot(4, 0, 2) @ U)[0, 1].real < 0: U = U @ np.diag([1, -1])
C = sum(4 / 3**.5 * s * S[0][a] @ S[1][b_] @ S[2][c] for a, b_, c, s in ((0, 1, 2, 1), (1, 2, 0, 1), (2, 0, 1, 1), (0, 2, 1, -1), (2, 1, 0, -1), (1, 0, 2, -1)))
fl = chain([np.array([[0, 1.], [-1, 0]])] * 4); TU = U.conj().T @ fl @ U.conj()    # time reversal on the singlets in this basis
check("C: S1.S(p+1) on the singlets = -1/4 + u_p.(X,Z)/2", all(abs(U.conj().T @ dot(4, 0, p + 1) @ U + np.eye(2) / 4 - (u[p, 0] * X + u[p, 1] * Z) / 2).max() < 1e-12 for p in range(3)))
c2 = U.conj().T @ C @ U; check("C: (4/sqrt 3) S1.(S2 x S3) maps singlets to singlets and is +Y or -Y there", min(abs(c2 - Y).max(), abs(c2 + Y).max()) < 1e-12 and abs(C @ U - U @ c2).max() < 1e-12)
check("C: time reversal is complex conjugation on the singlets", abs(TU @ TU.conj() - np.eye(2)).max() < 1e-12 and abs(TU - TU[0, 0] * np.eye(2)).max() < 1e-12)
E = np.array([[1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]) / 2
def link(M):                                                      # couplings >= 0 of a link with matrix M
    c = max(0, 8 / 3 * (u @ M @ u.T).max()); J = E.T @ np.sqrt(np.maximum(c - 8 / 3 * u @ M @ u.T, 0)) @ E; return J - J.min(), c
rng = np.random.default_rng(3); ok = True; UU = np.kron(U, U); st = [X, Z]
for _ in range(3):
    M = rng.normal(size=(2, 2)); J, c = link(M)
    TP = sum(J[i, j] * np.kron(S[i][a], S[j][a] @ np.eye(16)) @ UU for i in range(4) for j in range(4) for a in range(3)); h = -.5 * TP.conj().T @ TP
    ok &= J.min() >= 0 and abs(h + 1.5 * c * np.eye(4) - sum(M[i, j] * np.kron(st[i], st[j]) for i in range(2) for j in range(2))).max() < 1e-11
check("C: every real matrix M of two qubits from one link with couplings >= 0", ok)
def sixspins(l, mx, f, direct=1.0):                              # target mx X P12 + f.(X,Z); spins 4, 5 real
    Mv = np.array([2 * mx, 0]); c0 = max((u @ Mv).max(), 0); x = np.sqrt(np.maximum(c0 - u @ Mv, 0)); Jk = x @ E; Jk = Jk - Jk.min()
    F = np.array(f) + np.array([mx / 2, 0]) - .75 * Mv; J = {(i, j): 1.0 for j in range(4) for i in range(j)}
    for p in range(3): J[0, p + 1] += l * l * 4 / 3 * F @ u[p]
    for k in range(4): J[k, 4] = J[k, 5] = l * Jk[k]
    J[4, 5] = 2 * c0 * l * l * direct
    H = sum(v * dot(6, i, j) for (i, j), v in J.items()); e = np.linalg.eigvalsh(H)[:8]; P = 2 * dot(2, 0, 1) + np.eye(4) / 2
    t = np.linalg.eigvalsh(mx * np.kron(X, P) + f[0] * np.kron(X, np.eye(4)) + f[1] * np.kron(Z, np.eye(4))); return abs((e - e.mean()) / l**2 - t + t.mean()).max(), min(J.values())
r = [sixspins(l, mx, (.3, -.5)) for mx in (.7, -.7) for l in (.02, .01)]; s = sixspins(.01, .7, (.3, -.5), .9)
check("C: six spins, exchange only, all 15 couplings >= 0, give m X P12 + fields, error ~ l", all(a[0] < .06 and a[1] >= 0 for a in r) and all(1.6 < r[i][0] / r[i + 1][0] < 4.6 for i in (0, 2)), "errors", *["%.4f" % a[0] for a in r], "smallest coupling %.1e" % min(a[1] for a in r))
check("   control: direct bond 10 per cent too small fails", s[0] > .1, "error %.3f" % s[0])
print("peak MB %.0f" % memory()); print("ALL PASSED" if not bad else "SOME BAD"); sys.exit(bad > 0)
