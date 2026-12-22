#!/usr/bin/env python3
"""Part 5: one dressing step of Section 8, carried out literally for N = 4, 5, 6 (floating point; an illustration only).

H = sum P^(1), V = (1/2) sum_{l>=1} v_l sum_m rho_lm^* rho_lm.  Every density component is split by the energy filter into a raising,
a null and a lowering part; the words are ordered as in Lemma 6.3.  Printed for the kernels 1/r, erf(Kr)/r and exp(-r^2):
  z    range of the quotient V'^0/H on the complement of Omega        rem  |Rem|/(N lambda^2) after one step
  E_j  Rayleigh-Schroedinger coefficients of the lowest energy (kernel 1/r)
Tested: V = A_w + c + V'^0 + T^+ + (T^+)^*, A_w >= 0, A_w Omega = V'^0 Omega = 0, no raising part in the dipole component,
finite quotient V'^0/H at Omega + eps psi for eps -> 0.
usage: part5_dressing.py N             exit code 0 if every test passes
       part5_dressing.py N --control   the undressed V - <V> is used instead; its quotient must be unbounded (exit code 1)
"""
import math
import sys
from itertools import combinations
from math import comb, lgamma, pi, sqrt
import numpy as np
import scipy.linalg as la
import scipy.sparse as sp
from scipy.special import erf

N = int(sys.argv[1]); control = "--control" in sys.argv; q = 3 * (N - 1); s = q / 2; R = sqrt(q / 2); n1 = q + 1; ok = True


def test(name, cond):
    global ok
    ok &= bool(cond); print(("PASS " if cond else "FAIL ") + name)


sz = np.array([s - j for j in range(n1)]); Sp = np.zeros((n1, n1))
for j in range(1, n1): Sp[j - 1, j] = sqrt(s * (s + 1) - sz[j] * (sz[j] + 1))
Sm = Sp.T; T = {}
for l in range(1, q + 1):                       # T(Y_ll) = gamma_l S_+^l, then lowering
    X = np.linalg.matrix_power(Sp, l) * math.exp(0.5 * (lgamma(2 * l + 2) - 2 * lgamma(l + 1) - math.log(4 * pi)) + lgamma(q + 2) - lgamma(q + l + 2)); T[l, l] = X
    for m in range(l, -l, -1): X = (Sm @ X - X @ Sm) / sqrt(l * (l + 1) - m * (m - 1)); T[l, m - 1] = X
t, wt = np.polynomial.legendre.leggauss(600)


def coeff(f): return {l: 2 * pi * float(np.sum(wt * f(R * np.sqrt(2 - 2 * t)) * np.polynomial.legendre.Legendre.basis(l)(t))) for l in range(1, q + 1)}


kernels = {"1/r": {l: 4 * pi / ((2 * l + 1) * R) for l in range(1, q + 1)}, "erf(r)/r": coeff(lambda r: erf(r) / r),
           "erf(r/2)/r": coeff(lambda r: erf(r / 2) / r), "exp(-r^2)": coeff(lambda r: np.exp(-r * r))}
allst = {}
for c in combinations(range(n1), N): allst.setdefault(sum(c), []).append(c)
J0 = N * q // 2; idx = {k: {c: i for i, c in enumerate(L)} for k, L in allst.items()}; sub = {}
for c in combinations(range(n1), N - 2): d = sub.setdefault(sum(c), {}); d[c] = len(d)


def Hsec(k):
    r, cc, d = [], [], []; off = {}; tot = 0; co = {}
    for b in range(1, 2 * q):
        if k - b in sub: off[b] = tot; tot += len(sub[k - b])
        S = comb(2 * q, b) * b * (2 * q - b) / (2 * q - 1)
        for i in range(n1):
            if i < b - i <= q: co[i, b - i] = sqrt(2) * (b - 2 * i) * sqrt(comb(q, i) * comb(q, b - i) / S)
    for a, c in enumerate(allst[k]):
        for x in range(N):
            for y in range(x + 1, N):
                b = c[x] + c[y]; r.append(off[b] + sub[k - b][c[:x] + c[x + 1:y] + c[y + 1:]]); cc.append(a); d.append(co[c[x], c[y]] * (-1) ** (x + y))
    Q = sp.csr_matrix((d, (r, cc)), shape=(tot, len(allst[k]))); return (Q.T @ Q).toarray()


def hops(k, m):
    r, c, o, i, g = [], [], [], [], []; tgt = idx[k - m]
    for a, st in enumerate(allst[k]):
        for p, j in enumerate(st):
            jj = j - m; rest = st[:p] + st[p + 1:]
            if jj < 0 or jj > q or jj in rest: continue
            pp = sum(1 for z in rest if z < jj); r.append(tgt[rest[:pp] + (jj,) + rest[pp:]]); c.append(a); o.append(jj); i.append(j); g.append((-1) ** (p + pp))
    return [np.array(z) for z in (r, c, o, i, g)]


E0, U0 = la.eigh(Hsec(J0)); n = len(E0); g = 0.5; assert E0[1] > g; E0[0] = 0.0
print("N=%d q=%d dim=%d gap of H: %.4f, filter gap 0.5" % (N, q, n, E0[1]))


def step(x): x = np.clip(x, 0, 1); return x * x * x * (10 - 15 * x + 6 * x * x)
def up(w): return step((w - g / 2) / (g / 4))


parts = {}
for m in range(-q, q + 1):
    if J0 - m not in allst: continue
    Em, Um = (E0, U0) if m == 0 else la.eigh(Hsec(J0 - m)); Em = np.where(abs(Em) < 1e-9, 0, Em); w = Em[:, None] - E0[None, :]
    r, c, o, i, sg = hops(J0, m)
    for l in range(max(1, abs(m)), q + 1):
        X = Um.T @ (sp.csr_matrix((T[l, m][o, i] * sg, (r, c)), shape=(len(Em), n)) @ U0); Xp = X * up(w); Xm = X * up(-w); a = X - Xp; Xn = a - Xm
        P = parts.setdefault(l, [np.zeros((n, n)) for _ in range(4)] + [0.]); Z = Xm.T @ Xn
        P[0] += X.T @ X / 2; P[1] += a.T @ a / 2; P[2] += Xm.T @ Xp / 2; P[3] += (Z + Z.T + Xm.T @ Xm) / 2; P[4] = max(P[4], abs(Xp).max())
D = E0[:, None] - E0[None, :]; CP = up(D); C0 = 1 - CP - up(-D); Inv = np.where(CP > 0, 1 / np.where(CP > 0, D, 1), 0); rs = 1 / np.sqrt(E0[1:])
if not control: test("the dipole component has no raising part", parts[1][4] < 1e-12)
for name, v in kernels.items():
    V, Aw, RR, N0 = (sum(v[l] * parts[l][k] for l in v) for k in range(4)); C1 = V - Aw - RR - RR.T - N0
    Vn = N0 + C0 * C1; c1 = Vn[0, 0]; Vn = Vn - c1 * np.eye(n); Tp = RR + CP * C1
    if control: Vn = V - c1 * np.eye(n)
    psi = V[:, 0].copy(); psi[0] = 0; psi /= np.linalg.norm(psi); quo = []
    for ep in (1e-1, 1e-2, 1e-3, 1e-4): x = -ep * psi; x[0] += 1; quo.append((x @ Vn @ x) / (x @ (E0 * x)))
    if control:
        print("  %-10s (V-<V>)/H at Omega + eps psi, eps = 1e-1 ... 1e-4: " % name + " ".join("%.3g" % z for z in quo)); test(name + ": quotient stays bounded", abs(quo[-1]) < 10 * abs(quo[0]) + 1); continue
    dev = abs(V - Aw - c1 * np.eye(n) - Vn - Tp - Tp.T).max()
    test(name + ": decomposition, A_w >= 0, A_w Omega = V'^0 Omega = 0", dev < 1e-12 and la.eigvalsh(Aw)[0] > -1e-12 and np.linalg.norm(Aw[:, 0]) + np.linalg.norm(Vn[:, 0]) < 1e-12)
    e = la.eigvalsh(rs[:, None] * Vn[1:, 1:] * rs[None, :]); test(name + ": quotient V'^0/H at Omega + eps psi stays in its range", all(e[0] - 1e-6 <= z <= e[-1] + 1e-6 for z in quo))
    S1 = -(Tp * Inv - (Tp * Inv).T); ev, US = la.eigh(1j * S1); rem = []
    for lam in (0.25, 1.0):
        W = ((US * np.exp(-1j * lam * ev)) @ US.conj().T).real; Rem = W.T @ (np.diag(E0) + lam * V) @ W - np.diag(E0) - lam * (c1 * np.eye(n) + Aw + Vn)
        rem.append(np.abs(la.eigvalsh((Rem + Rem.T) / 2)).max() / (N * lam * lam))
    print("  %-10s z in [%.3f, %.3f]   rem = %.4f (lambda = 1/4), %.4f (lambda = 1)" % (name, e[0], e[-1], *rem))
if control: print("RESULT part 5, control:", "accepted (this is an error)" if ok else "refused, as it must be"); sys.exit(0 if ok else 1)
V = sum(kernels["1/r"][l] * parts[l][0] for l in parts); ph = [np.eye(n)[:, 0]]; En = [0.0]
for k in range(1, 7):
    b = V @ ph[k - 1]; En.append(b[0]); x = -b + sum(En[j] * ph[k - j] for j in range(1, k + 1)); x[0] = 0; x[1:] /= E0[1:]; ph.append(x)
print("  1/r: E_j/N for j = 2 ... 6: " + " ".join("%.2e" % (x / N) for x in En[2:]))
print("RESULT part 5, N=%d: %s" % (N, "all tests passed" if ok else "a test FAILED")); sys.exit(0 if ok else 1)
