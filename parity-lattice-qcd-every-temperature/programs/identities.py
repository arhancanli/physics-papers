"""Random gluon fields (SU(3) and U(2)) on a torus: the finite identities of Sections 2, 3 and 7.
Kinds: staggered (S), Wilson with |M| > 4 (W), twisted doublet with several M, M = 0 included (T)."""
import sys
import numpy as np
from lattice import Torus, GAM, G5, dg, rel, rss

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
worst = 0.0


def check(kind, dims, nc, special, par, alpha, control=False):
    global worst
    L = Torus(dims, nc)
    N, per = dims[0], L.n // dims[0]
    U = L.random_field(rng, special)
    e = {}
    # quark operator of the whole kind; the flavour is the outermost index for the doublet
    if kind == "S":
        D = lambda U: L.staggered(U, par["m"], alpha)
        gap, spin = 1 / par["m"], 1
        S = L.sign(sum) @ L.theta()
    elif kind == "W":
        D = lambda U: L.wilson(U, par["M"], 0.0, alpha)
        gap, spin = 1 / (abs(par["M"]) - 4), 4
        S = np.kron(GAM[0] @ G5, L.theta())
    else:
        def D(U):
            a, b = L.wilson(U, par["M"], par["mu"], alpha), L.wilson(U, par["M"], -par["mu"], alpha)
            return np.block([[a, 0 * a], [0 * a, b]])
        gap, spin = 1 / par["mu"], 8
        S = np.kron(np.array([[0, 1], [1, 0]]), np.kron(GAM[0] @ G5, L.theta()))
    A = D(U)
    inv = np.linalg.inv(A)
    sgn, logdet = np.linalg.slogdet(A)
    e["det>0"] = abs(sgn - 1)
    e["gap"] = max(0.0, np.linalg.norm(inv, 2) / gap - 1)
    e["reflection of D"] = rel(D(L.reflect(U)), S @ A @ dg(S))
    if kind != "S":
        h = np.kron(G5, np.eye(L.n)) @ L.wilson(U, par["M"], 0.0, alpha)
        hr = np.kron(G5, np.eye(L.n)) @ L.wilson(L.reflect(U), par["M"], 0.0, alpha)
        S1 = np.kron(GAM[0] @ G5, L.theta())
        e["h(theta U) = -S h S^-1"] = max(rel(hr, -S1 @ h @ dg(S1)), rel(h, dg(h)))
    # slice matrices read off from D itself
    V = [np.zeros((per, per), complex) for _ in range(N)]
    for x in L.sites:
        i = L.ix[(0,) + x[1:]] * nc
        V[x[0]][i:i + nc, i:i + nc] = U[0][x]
    if kind == "S":
        eps = L.sign(lambda x: sum(x[1:]))[:per, :per]

        def Q(M, s):
            slm = M[s * per:(s + 1) * per, s * per:(s + 1) * per]   # m + (-1)^s D_Sigma
            M1 = slm if s % 2 == 0 else eps @ slm @ eps             # m + D_Sigma
            return np.block([[-2 * eps @ M1, eps], [eps, 0 * eps]]), 1.0
        g0 = np.kron(np.array([[0, 1], [-1, 0]]), eps)
        dim, sg = per, -1
        pref = 0.5 ** (per * N) * np.prod([np.linalg.det(v) for v in V])
    else:
        nf = spin // 4
        idx = lambda s, half: np.concatenate([np.arange(per) + s * per + (4 * f + a) * L.n for a in (2 * half, 2 * half + 1) for f in range(nf)])

        def Q(M, s):
            u, v = idx(s, 0), idx(s, 1)
            B, C, Cm, B2 = M[np.ix_(u, u)], M[np.ix_(u, v)], M[np.ix_(v, u)], M[np.ix_(v, v)]
            e["slice form"] = max(e.get("slice form", 0), rel(B, dg(B)), rel(B2, B), rel(-Cm, dg(C)))
            Bi = np.linalg.inv(B)
            return np.block([[Bi, -Bi @ C], [-dg(C) @ Bi, B + dg(C) @ Bi @ C]]), np.linalg.det(B)
        fl = np.array([[0, 1], [1, 0]]) if nf == 2 else np.eye(1)
        g0 = np.kron(np.kron(np.array([[0, 1], [-1, 0]]), np.eye(2)), np.kron(fl, np.eye(per)))
        dim, sg = 2 * nf * per, 1
        pref = np.prod([np.linalg.det(v) ** (2 * nf) for v in V])
    q = [Q(A, s) for s in range(N)]
    big = [np.kron(np.eye(2 * dim // per), v) for v in V]

    def mon(K):
        X = np.eye(2 * dim, dtype=complex)
        for s in range(N):
            X = dg(big[s]) @ K[s] @ q[s][0] @ X
        return np.linalg.slogdet(np.eye(2 * dim) + X)
    one = [np.eye(2 * dim)] * N
    m1 = mon(one)
    d = np.prod([x[1] for x in q])
    e["determinant formula"] = abs(np.exp(m1[1] - logdet) * m1[0] / sgn * pref * d - 1)
    e["Q* = Q"] = max(rel(x[0], dg(x[0])) for x in q)
    e["g0 Q g0^-1 = +-Q^-1"] = max(rel(g0 @ x[0] @ dg(g0), sg * np.linalg.inv(x[0])) for x in q)
    # insertions at two steps
    K = [k.astype(complex) for k in one]
    for s in (0, 1):
        J = rng.choice(2 * dim, 4, replace=False)
        K[s] = K[s].copy()
        K[s][np.ix_(J, J)] += 0.5 * (rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4)))
    mk = mon(K)
    ratio = np.exp(mk[1] - m1[1]) * mk[0] / m1[0]
    Kp = [np.linalg.inv(g0 @ dg(k) @ dg(g0)) for k in K]
    mp = mon(Kp)
    conj = np.exp(mp[1] - m1[1]) * mp[0] / m1[0] * np.prod([np.linalg.det(dg(k)) for k in K])
    e["complex conjugation"] = abs(conj / np.conj(ratio) - 1)
    # covariance from D^-1
    G = np.zeros((2 * dim * N, 2 * dim * N), complex)
    src = np.zeros((A.shape[0], 2 * dim * N), complex)
    for s in range(N):
        sn, z, o = (s + 1) % N, (-1.0 if s == N - 1 else 1.0), 2 * dim * s
        if kind != "S":
            src[idx(sn, 0), o:o + dim] = z * dg(np.kron(np.eye(2 * nf), V[s]))
            src[idx(s, 1), o + dim:o + 2 * dim] -= np.eye(dim)
        else:
            ep = eps if (s + 1) % 2 else np.eye(per)
            src[s * per:(s + 1) * per, o:o + per] += 0.5 * ep
            src[sn * per:(sn + 1) * per, o + per:o + 2 * per] += 0.5 * z * dg(V[s]) @ ep
    a = inv @ src
    for s in range(N):
        sn, z, o = (s + 1) % N, (-1.0 if s == N - 1 else 1.0), 2 * dim * s
        if kind != "S":
            G[o:o + dim] = -a[idx(s, 0)]
            G[o + dim:o + 2 * dim] = -z * np.kron(np.eye(2 * nf), V[s]) @ a[idx(sn, 1)]
            G[o + dim:o + 2 * dim, o + dim:o + 2 * dim] += np.eye(dim)
        else:
            ep = eps if (s + 1) % 2 else np.eye(per)
            G[o:o + per] = -ep @ (z * V[s] @ a[sn * per:(sn + 1) * per])
            G[o:o + per, o:o + per] += np.eye(per)
            G[o + per:o + 2 * per] = -ep @ a[s * per:(s + 1) * per]
    kap = np.zeros_like(G)
    for s in range(N):
        o = 2 * dim * s
        kap[o:o + 2 * dim, o:o + 2 * dim] = K[s] - np.eye(2 * dim)
    e["covariance formula"] = abs(np.linalg.det(np.eye(len(G)) + G @ kap) / ratio - 1)
    e["norm of covariance"] = max(0.0, np.linalg.norm(G, 2) / (1 + gap) - 1)
    # reflection of one-step averages in the gauge V = 1
    U1 = L.random_field(rng, special, axial=False)
    q1 = [Q(D(U1), s)[0] for s in range(N)]

    def one_step(order, K0):
        X = np.eye(2 * dim, dtype=complex)
        for s in order:
            X = q1[s] @ X
        return np.linalg.det(np.eye(2 * dim) + K0 @ X) / np.linalg.det(np.eye(2 * dim) + X)
    fwd = [(1 + s) % N for s in range(N)]                 # U_1, U_2, ..., U_0
    bwd = [(1 - s) % N for s in fwd]                      # slices of the reflected field
    e["reflected one-step average"] = abs(one_step(bwd, K[0]) / np.conj(one_step(fwd, dg(K[0]))) - 1)
    bad = max(e.values())
    if control:                    # an odd side: the signs of staggered quarks do not exist, the identities must fail
        print("control: staggered quarks, odd side", dims, "| largest error %.1e, as it must be large" % bad)
        worst = max(worst, 0.0 if bad > 1e-2 else 1.0)
        return
    worst = max(worst, bad)
    if bad > 1e-7:
        print("   failed:", {k: "%.1e" % v for k, v in e.items() if v > 1e-7})
    print(kind, dims, "SU(%d)" % nc if special else "U(%d)" % nc, par, "alpha=%.2f" % alpha, "| %d checks, largest error %.1e (%s)" % (len(e), bad, max(e, key=e.get)))


pi = np.pi
check("S", (4, 2, 2, 2), 3, True, dict(m=0.3), pi)
check("S", (4, 4, 2, 2), 2, False, dict(m=0.05), pi + 1.0)
check("W", (4, 2, 2, 1), 3, True, dict(M=4.5), pi)
check("W", (4, 3, 2, 1), 2, False, dict(M=-4.2), 0.4)
for M in (3.3, 2.0, 0.7, 0.0):
    check("T", (4, 2, 2, 1), 3, True, dict(M=M, mu=0.2), pi)
check("T", (4, 3, 2, 1), 2, False, dict(M=2.0, mu=0.1), pi + 1.0)
check("S", (4, 4, 2, 1), 2, False, dict(m=0.05), pi + 1.0, control=True)
print("RESULT", "ok" if worst < 1e-7 else "FAIL", "largest error %.1e" % worst)
print("memory %.0f MB" % rss(), file=sys.stderr)
