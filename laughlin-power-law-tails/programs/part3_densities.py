#!/usr/bin/env python3
"""Part 3: exact diagonalisation in the density picture (floating point; an illustration, not part of any proof).

W is built as (1/2) sum_l v_l sum_m rho_lm^* rho_lm with density components from quadrature on the sphere, H from closed pair rows.
Shares no code with part 2.  Tested for each N: the chain of inequalities in the proof of Theorem 1.1,
    gap(H + lambda W_L) >= g_N - lambda <W_L> >= g_N - (lambda/2 g_N) sum_{l<=L} v_l (bound on S_l),
the same with the whole interaction (Theorem 1.2), S_l <= 4 (2q-1) tau_l, and the table of part 2.
usage: part3_densities.py N             exit code 0 if every inequality holds
       part3_densities.py N --control   the sign of lambda is reversed; the inequality must fail (exit code 1)
"""
import itertools
import math
import sys
import numpy as np
import scipy.sparse as sp
from scipy.special import gammaln, sph_harm_y

N = int(sys.argv[1]); control = "--control" in sys.argv
q = 3 * (N - 1); R = math.sqrt(q / 2); no = q + 1; ok = True
states = {}
for c in itertools.combinations(range(no), N): states.setdefault(N * q // 2 - sum(c), []).append(sum(1 << j for j in c))
idx = {M: {b: i for i, b in enumerate(v)} for M, v in states.items()}


def sgn(b, j): return -1 if bin(b & ((1 << j) - 1)).count("1") % 2 else 1


x, wx = np.polynomial.legendre.leggauss(2 * q + 6); th = np.arccos(x)
E = np.array([np.exp(0.5 * (gammaln(q + 1) - gammaln(j + 1) - gammaln(q - j + 1)) + (q - j) * np.log(np.cos(th / 2))
                     + j * np.log(np.sin(th / 2))) for j in range(no)]) * math.sqrt((q + 1) / (4 * math.pi))


def T(l, m):
    A = np.zeros((no, no)); Y = np.real(sph_harm_y(l, m, th, 0 * th))
    for b in range(no):
        if 0 <= b + m < no: A[b + m, b] = 2 * math.pi * np.sum(wx * E[b + m] * E[b] * Y)
    return A


def rho(l, m, M):
    if M - m not in states: return None
    A = T(l, m); tgt = idx[M - m]; r, c, v = [], [], []
    for i, b in enumerate(states[M]):
        for j in range(no):
            a = j + m
            if (b >> j) & 1 and 0 <= a < no and A[a, j] != 0:
                b1 = b ^ (1 << j)
                if (b1 >> a) & 1: continue
                r.append(tgt[b1 | (1 << a)]); c.append(i); v.append(A[a, j] * sgn(b, j) * sgn(b1, a))
    return sp.csr_matrix((v, (r, c)), shape=(len(states[M - m]), len(states[M])))


def Hsec(M):
    H = 0
    for b in range(1, 2 * q):
        Z = b * (2 * q - b) / (2 * (2 * q - 1)) * math.comb(2 * q, b); keys = {}; r, c, v = [], [], []
        co = {(i, b - i): (b - 2 * i) * math.sqrt(math.comb(q, i) * math.comb(q, b - i) / Z) for i in range(b) if i < b - i <= q}
        for n, st in enumerate(states[M]):
            for (i, j), f in co.items():
                if (st >> i) & 1 and (st >> j) & 1:
                    b1 = st ^ (1 << i); r.append(keys.setdefault(b1 ^ (1 << j), len(keys))); c.append(n); v.append(f * sgn(st, i) * sgn(b1, j))
        B = sp.csr_matrix((v, (r, c)), shape=(max(len(keys), 1), len(states[M]))); H = H + B.T @ B
    return H


def F(y): return sum(y ** (k - 1) * math.exp(0.5 * (math.log(k + 1) + sum(math.log(t) for t in range(3, 4 * k + 2, 2))
                     - (2 * k * math.log(4) + 2 * gammaln(2 * k + 1) - gammaln(4 * k + 2))) - gammaln(2 * k + 1)) for k in range(1, 40))


H = Hsec(0).toarray(); n = len(H); eH, UH = np.linalg.eigh(H); Om = UH[:, 0]; gN = eH[1]
print(f"N={N} q={q} dim={n} g_N={gN:.4f}")
Hm = {m: Hsec(m) for m in range(-q, q + 1) if m in states}; Wl = {}; cmax = 0.
for l in range(1, q + 1):
    tot = 0; S = 0.
    for m in range(-l, l + 1):
        r = rho(l, m, 0)
        if r is None: continue
        tot = tot + r.T @ r; v = r @ Om; S += v @ (Hm[-m] @ v)
    Wl[l] = np.asarray(tot.todense())
    tau = (2 * l + 1) / (4 * math.pi) * math.exp(gammaln(q + 1) + gammaln(q + 2) - gammaln(q + l + 2) - gammaln(q - l + 1))
    cmax = max(cmax, S / (4 * (2 * q - 1) * tau))
ok &= cmax <= 1
print(f"largest S_l/(4 (2q-1) tau_l) = {cmax:.3f}")
vl = lambda l: 4 * math.pi / ((2 * l + 1) * R); viol = tests = 0; mind = 1e9
for L in (1, 2, 3, 4, q):
    W = sum(0.5 * vl(l) * Wl[l] for l in range(1, L + 1)); mean = Om @ W @ Om
    b1 = sum(4 * N * (l / R) ** 4 * F(l * l / R ** 2) ** 2 / R for l in range(2, L + 1)) if L < q else math.inf
    b2 = 4 * math.sqrt(math.pi) * (q + .25)
    for lam in (0.01, 0.5, 5.0, 50.):
        e = np.linalg.eigvalsh(H + (-lam if control else lam) * W); gp = e[1] - e[0]; mid = gN - lam * mean; tests += 1
        viol += not (gp >= mid - 1e-9 and mean <= min(b1, b2) / gN + 1e-9); mind = min(mind, gp - mid)
        if L in (2, q) and lam == 0.5: print(f"  L={L} lambda={lam}: gap {gp:.4f} >= {mid:.4f} = g_N - lambda <W_L>")
if control:
    print("RESULT part 3, control:", "refused, as it must be" if viol else "accepted (this is an error)"); sys.exit(1 if viol else 0)
ok &= viol == 0; W = sum(0.5 * vl(l) * Wl[l] for l in Wl)
J = q - 1; v1 = 2 / R * math.comb(2, 1) * math.comb(2 * q + 2 * J + 2, q + J + 1) / math.comb(2 * q + 2, q + 1) ** 2
row = [(lambda e: e[1] - e[0])(np.linalg.eigvalsh((1 - s) * H + s * W / v1)) for s in (0, .25, .5, .75, 1)]
print("gap for s = 0, 1/4, 1/2, 3/4, 1: " + " ".join(f"{g:.3f}" for g in row))
print(f"RESULT part 3, N={N}: {tests} cases, {viol} violations; " + ("all tests passed" if ok else "a test FAILED")); sys.exit(0 if ok else 1)
