#!/usr/bin/env python3
"""Part 2: exact diagonalisation in the pair picture (floating point; an illustration, not part of any proof).

The pair channels are found from the eigenvectors of J^2 on pairs, the interaction 1/r from its closed pseudopotentials.
Shares no code with part 3, which builds the same operators from density components.
Printed: the gap of (1-s) H + s W/v_1, s = 0, 1/4, 1/2, 3/4, 1, where W is the projected interaction 1/r.
usage: part2_pairs.py N [N ...]     (sphere, 3(N-1) flux quanta, sector S_z = 0, which meets every multiplet; N(N-1) even)
"""
import math
import sys
from math import comb
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla


def pairs_of(q, b): return [(i, b - i) for i in range(max(0, b - q), (b + 1) // 2) if i < b - i]


def pair_modes(q):
    """for each index sum b: the pairs i<j and a dictionary m -> unit vector of channel J = q-m."""
    s = q / 2; out = {}
    for b in range(1, 2 * q):
        prs = pairs_of(q, b); A = np.zeros((len(prs),) * 2)
        for a, (i, j) in enumerate(prs):
            mi, mj = s - i, s - j; A[a, a] += 2 * s * (s + 1) + 2 * mi * mj
            for ii, jj in ((i - 1, j + 1), (i + 1, j - 1)):
                if min(ii, jj) < 0 or max(ii, jj) > q or ii == jj: continue
                f = math.sqrt((s - mi) * (s + mi + 1) * (s + mj) * (s - mj + 1)) if ii == i - 1 else \
                    math.sqrt((s + mi) * (s - mi + 1) * (s - mj) * (s + mj + 1))
                sg = 1
                if ii > jj: ii, jj, sg = jj, ii, -1
                A[a, prs.index((ii, jj))] += sg * f
        w, U = np.linalg.eigh((A + A.T) / 2); d = {}
        for x, u in zip(w, U.T):
            J = (-1 + math.sqrt(1 + 4 * max(x, 0))) / 2; assert abs(J - round(J)) < 1e-6
            d[q - round(J)] = u
        out[b] = (prs, d)
    return out


def basis(N, q):
    res = []

    def rec(pos, left, rem, mask):
        if left == 0:
            if rem == 0: res.append(mask)
            return
        for j in range(pos, q + 1):
            if j * left + left * (left - 1) // 2 > rem: break
            rec(j + 1, left - 1, rem - j, mask | (1 << j))
    rec(0, N, N * q // 2, 0)
    return np.array(sorted(res), dtype=np.int64)


def pattern(q, B):
    R = []; C = []; S = []; Q = []; quads = []
    between = lambda mask, i, j: np.bitwise_count(mask & (((1 << j) - 1) & ~((1 << (i + 1)) - 1)))
    for b in range(1, 2 * q):
        prs = pairs_of(q, b)
        for a, (i, j) in enumerate(prs):
            idx = np.nonzero(((B >> i) & 1) & ((B >> j) & 1))[0]
            if len(idx) == 0: continue
            r = B[idx] ^ ((1 << i) | (1 << j)); s1 = between(B[idx], i, j)
            for a2, (k, l) in enumerate(prs):
                free = (((r >> k) & 1) == 0) & (((r >> l) & 1) == 0)
                if not free.any(): continue
                r2 = r[free] | ((1 << k) | (1 << l)); s2 = between(r2, k, l)
                R.append(np.searchsorted(B, r2).astype(np.int32)); C.append(idx[free].astype(np.int32))
                S.append((1 - 2 * ((s1[free] + s2).astype(np.int64) & 1)).astype(np.int8))
                Q.append(np.full(free.sum(), len(quads), dtype=np.int32)); quads.append((b, a, a2))
    return tuple(map(np.concatenate, (R, C, S, Q))) + (quads,)


def pseudo(q, m):
    """energy of the chord interaction 1/r in the pair channel J = q-m"""
    J = q - m
    return 2 / math.sqrt(q / 2) * comb(2 * q - 2 * J, q - J) * comb(2 * q + 2 * J + 2, q + J + 1) / comb(2 * q + 2, q + 1) ** 2


def lowest(H, k=3):
    if H.shape[0] < 400: return np.linalg.eigh(H.toarray())
    v0 = np.random.default_rng(0).normal(size=H.shape[0]); e, U = sla.eigsh(H, k=k, which="SA", tol=1e-9, v0=v0)
    o = np.argsort(e); return e[o], U[:, o]


for N in map(int, sys.argv[1:]):
    q = 3 * (N - 1); assert N * q % 2 == 0
    B = basis(N, q); pm = pair_modes(q); r, c, s, Q, quads = pattern(q, B); D = len(B)

    def op(vm):
        val = np.array([sum(vm.get(m, 0.0) * u[a2] * u[a] for m, u in pm[b][1].items()) for b, a, a2 in quads])
        return sp.csr_matrix((val[Q] * s, (r, c)), shape=(D, D))
    H = op({1: 1.0}); v1 = pseudo(q, 1); W = op({m: pseudo(q, m) / v1 for m in range(1, q + 1, 2)})
    e, U = lowest(H); Om = U[:, 0]; W0 = Om @ (W @ Om); assert abs(e[0]) < 1e-8
    gaps = [e[1] - e[0]] + [(lambda x: x[1] - x[0])(lowest((1 - t) * H + t * W)[0]) for t in (.25, .5, .75, 1.)]
    print(f"N={N} q={q} dim={D} v_1={v1:.4f} gap for s = 0, 1/4, 1/2, 3/4, 1: " + " ".join(f"{g:.3f}" for g in gaps), flush=True)
    print(f"RESULT part 2, N={N}: (<W>_Omega - min W)/(N v_1) = {(W0 - lowest(W)[0][0]) / N:.5f}", flush=True)
