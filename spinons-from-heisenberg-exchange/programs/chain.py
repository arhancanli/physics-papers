#!/usr/bin/env python3
"""Exact diagonalisation (floating point, numpy) of small chains.
 1  TEN spins 1/2 with couplings S_i.S_j >= 0 only -> two tetrahedra (qubits a, b) and spins 1, 2
    -> order two: (1-Z_a)/2 + mu g X_a (P_12 - e X_b) -> order two again: 2 e g^2 mu^2 P_12 X_b.
 2  Lemma 5: two strings z1 z2 z3 P_12 and z1' z2' z3' P_23 with a common spin, four mediators each, order four, counterterm H_c
    (the Pauli letters of a string commute with everything here and are numbers +-1).
Ratios to the formulas must tend to 1; wrong counterterms must not."""
import itertools, resource, sys
import numpy as np
bad = []
U = np.array([[0, 1], [3 ** .5 / 2, -.5], [-3 ** .5 / 2, -.5]]); Ev = np.array([[1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]) / 2
n = 10; st = [s for s in range(2 ** n) if bin(s).count("1") == n // 2]; ix = {s: i for i, s in enumerate(st)}
def SS(i, j):
    M = np.zeros((len(st), len(st)))
    for c, s in enumerate(st):
        if ((s >> i) ^ (s >> j)) & 1: M[c, c] -= .25; M[ix[s ^ (1 << i) ^ (1 << j)], c] += .5
        else: M[c, c] += .25
    return M
B = {p: SS(*p) for p in itertools.combinations(range(n), 2)}
def chain(mu, lam, e=1, g=2 ** -.5, factor=1.0):
    """spins 0-3: a, 4-7: b, 8, 9: real spins 1, 2; returns coefficient / formula, smallest coupling, next level, coefficients of P_12 and X_b alone / formula"""
    J = {p: 0. for p in B}; m = mu * g
    for t in (0, 4):
        for p in itertools.combinations(range(t, t + 4), 2): J[p] += 1
    # link: s_a^T M s_b with M = -m e X X
    M = np.array([[-m * e, 0], [0, 0]]); G = np.array([[U[p] @ M @ U[q] for q in range(3)] for p in range(3)]) * 8 / 3
    T = Ev.T @ np.sqrt(np.maximum(G.max() - G, 0)) @ Ev; T -= min(0, T.min())
    for i in range(4):
        for j in range(4): J[(i, 4 + j)] += lam * T[i, j]
    # a with S_1 + S_2: gives 2 m X S1.S2 - 2 c0 S1.S2 + 3/2 m X
    Mv = np.array([2 * m, 0]); c0 = (U @ Mv).max(); Jk = np.sqrt(np.maximum(c0 - U @ Mv, 0)) @ Ev; Jk -= min(0, Jk.min())
    for k in range(4):
        for s in (8, 9): J[(k, s)] += lam * Jk[k]
    J[(8, 9)] += lam ** 2 * 2 * c0 * factor
    f = np.array([-m, -.5])                                            # field of the mediator and correction of the field
    for p in range(3): J[(0, p + 1)] += lam ** 2 * 4 / 3 * (f @ U[p])
    H = sum(J[p] * B[p] for p in B if J[p]); w, v = np.linalg.eigh(H)
    X = (B[(4, 6)] - B[(4, 7)]) * 2 / 3 ** .5; P12 = .5 * np.eye(len(st)) + 2 * B[(8, 9)]   # X_b on singlets
    lo = v[:, :4]; sg = np.linalg.eigvalsh(lo.T @ (X @ P12) @ lo)
    Q = X @ P12; Q = lo.T @ (Q + Q.T) @ lo / 2; Pl = lo.T @ P12 @ lo; Xl = lo.T @ X @ lo
    En = np.diag(w[:4] - w[:4].mean()); form = 2 * e * g * g * mu ** 2 * lam ** 2        # E = form * P_12 X_b + b P_12 + c X_b + d
    Z = np.stack([x.ravel() for x in (np.eye(4), Q, Pl, Xl)], 1); co = np.linalg.lstsq(Z, En.ravel(), rcond=None)[0] / form
    return co[1], min(x for x in J.values() if x != 0), (w[4] - w[3]) / lam ** 2, co[2:]

print("1  ten spins, couplings S_i.S_j only: coefficient of P_12 X_b in the four lowest levels (S^z = 0), divided by 2 e g^2 mu^2 lam^2")
r = []
for e in (1, -1):
    for mu, lam in ((.2, 2e-3), (.1, 5e-4), (.05, 2e-4)):
        q, Jmin, gap, sg = chain(mu, lam, e); r.append(abs(q - 1)); print("   e=%+d mu=%.2f lam=%.0e ratio %.5f  smallest coupling %.1e  next level %.3f  P_12 and X_b alone: %s" % (e, mu, lam, q, Jmin, gap, np.round(sg, 4))); r2 = abs(sg).max()
        if Jmin < 0: bad.append("negative coupling")
if not (r[0] > r[1] > r[2] and r[3] > r[4] > r[5] and max(r[2], r[5], r2) < .02): bad.append("chain does not converge")
w = chain(.05, 2e-4, 1, factor=.9); print("   control, direct bond 10 per cent too small: P_12 alone has %.1f times the coefficient of the target" % abs(w[3][0]))
if abs(w[3][0]) < 1: bad.append("control 1")

print("2  Lemma 5: effective Hamiltonian at order four on three spins (S^z = 1/2), four-letter strings with P_12 and P_23, H_1 = 0.3 P_13")
b3 = [3, 5, 6]
def sw(i, j):
    M = np.zeros((3, 3))
    for c, s in enumerate(b3):
        if ((s >> i) ^ (s >> j)) & 1: s ^= (1 << i) | (1 << j)
        M[b3.index(s), c] = 1
    return M
P12, P23, P13 = sw(0, 1), sw(1, 2), sw(0, 2); I3 = np.eye(3)
def order4(lam, x, y, k1, k2, fac=8., g1=.3, g2=.4, miss=False):
    med = [(g1, x, P12, e1, e2, k1 * e1 * e2) for e1 in (1, -1) for e2 in (1, -1)] + [(g2, y, P23, e1, e2, k2 * e1 * e2) for e1 in (1, -1) for e2 in (1, -1)]
    if miss: med = med[1:]
    N = len(med); D = 2 ** N; Hm = np.zeros((3 * D, 3 * D)); pop = np.array([bin(s).count("1") for s in range(D)]); idx = np.arange(D)
    V4 = .3 * P13 + fac * g1 ** 2 * g2 ** 2 * (P12 + P23 + P13)
    for r_ in range(3):
        for c_ in range(3):
            Hm[r_ * D + idx, c_ * D + idx] += (r_ == c_) * pop + lam ** 4 * V4[r_, c_]
            for a, (g, z, PP, e1, e2, e3) in enumerate(med):
                Hm[r_ * D + (idx ^ (1 << a)), c_ * D + idx] += lam * g * ((e1 * z[0] + e3 * z[1] + z[2]) * I3 + e2 * PP)[r_, c_]
    w, v = np.linalg.eigh(Hm); A = v[[0, D, 2 * D], :3]; u, s, vt = np.linalg.svd(A); O = u @ vt; He = O @ np.diag(w[:3] - w[:3].mean()) @ O.T / lam ** 4
    Tg = .3 * P13 + 96 * k1 * g1 ** 4 * np.prod(x) * P12 + 96 * k2 * g2 ** 4 * np.prod(y) * P23; Tg -= np.trace(Tg) / 3 * I3
    return (He * Tg).sum() / (Tg * Tg).sum(), np.linalg.norm(He - Tg, 2) / np.linalg.norm(Tg, 2)
for x, y, k1, k2 in (((1, 1, 1), (1, 1, 1), 1, 1), ((1, 1, 1), (-1, 1, 1), 1, 1), ((-1, 1, -1), (1, -1, 1), 1, -1), ((-1, -1, -1), (1, -1, -1), -1, 1)):
    res = [order4(l, x, y, k1, k2) for l in (.08, .04, .02)]; wr = order4(.02, x, y, k1, k2, fac=0.); wr2 = order4(.02, x, y, k1, k2, fac=4.)
    print("   x,y,k,k'=%s  lam=.08,.04,.02: ratio %s  relative error %s | control: no counterterm %.3f, half of it %.3f" % ((x, y, k1, k2), " ".join("%.4f" % q[0] for q in res), " ".join("%.4f" % q[1] for q in res), wr[1], wr2[1]))
    if not (res[0][1] > res[1][1] > res[2][1] and res[2][1] < .02 and wr[1] > 3 * res[2][1] and wr2[1] > 2 * res[2][1]): bad.append("order four %s" % ((x, y, k1, k2),))
mm = order4(.02, (1, 1, 1), (1, 1, 1), 1, 1, miss=True); print("   control, one mediator missing: relative error %.1f" % mm[1])
if mm[1] < 1: bad.append("control mediator")
print("peak memory %.0f MB" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2 ** 20)); print("FAILED: " + str(bad) if bad else "ALL CHECKS PASSED"); sys.exit(bool(bad))
