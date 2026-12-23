"""Floating-point test of the formulas of the paper in the plane (not part of the proof).

Matrices in the angular-momentum basis; every sector of given N and total degree L is finite, so there is no cut-off.
Usage: python3 -I check_plane.py
"""
import math
import os
import sys
from functools import lru_cache
import numpy as np
import scipy.sparse as sp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_torus import certificate, rotation

fact = math.factorial


@lru_cache(None)
def couple(M, k, m, mu, c, s):
    """<x^m y^mu | Z^M r^k>, normalised monomials, Z = s x + c y, r = -c x + s y"""
    if m + mu != M + k:
        return 0.
    v = sum(math.comb(M, i) * s ** i * c ** (M - i) * math.comb(k, m - i) * (-c) ** (m - i) * s ** (k - m + i)
            for i in range(max(0, m - k), min(M, m) + 1))
    return v * math.sqrt(fact(m) * fact(mu) / (fact(M) * fact(k)))


C3, S3 = math.sqrt(2 / 3), math.sqrt(1 / 3)


@lru_cache(None)
def states(N, L):
    out = []

    def rec(n, l, top, cur):
        if n == 0:
            if l == 0:
                out.append(tuple(cur))
            return
        for a in range(min(l, top), -1, -1):
            if a * n >= l:
                rec(n - 1, l - a, a, cur + [a])
    if L >= 0:
        rec(N, L, L, [])
    return out


@lru_cache(None)
def c(N, L, a):
    target = {x: i for i, x in enumerate(states(N - 1, L - a))}
    r, q, v = [], [], []
    for i, x in enumerate(states(N, L)):
        n = x.count(a)
        if n and L >= a:
            y = list(x)
            y.remove(a)
            r.append(target[tuple(y)])
            q.append(i)
            v.append(math.sqrt(n))
    return sp.csr_matrix((v, (r, q)), shape=(len(target), len(states(N, L))))


@lru_cache(None)
def T(N, L, J):
    return sum(math.sqrt(math.comb(J, m) / 2. ** J / 2) * (c(N - 1, L - m, J - m) @ c(N, L, m)) for m in range(J + 1)).toarray()


def H(N, L):
    return sum(T(N, L, J).T @ T(N, L, J) for J in range(L + 1))


@lru_cache(None)
def A(N, L, D, M):
    return sum((couple(M, D, m, M + D - m, C3, S3) * (T(N - 1, L - m, M + D - m) @ c(N, L, m).toarray()) for m in range(M + D + 1)),
               np.zeros((len(states(N - 3, L - M - D)), len(states(N, L)))))


def F(N, L, k, D, mu):
    out = np.zeros((len(states(N - 2, L - mu + k - D)), len(states(N, L))))
    for M in range(L - D + 1):
        m = M + k - mu
        if m < 0 or (N > 3 and not states(N - 3, L - M - D)):
            continue
        w = couple(M, k, m, mu, C3, S3)
        if w and out.shape[0] and (N > 3 or L == M + D):
            out += w * (c(N - 2, L - mu + k - D, m).T @ A(N, L, D, M))
    return out


def amplitude(L, d, e, Q):
    """u_d for the relative degree n = d + e and the centre level Q"""
    return sum((couple(Q, e, m, Q + e - m, math.sqrt(3) / 2, .5) * (A(3, L - m, d, Q + e - m) @ c(4, L, m).toarray())
                for m in range(Q + e + 1) if L - m == Q + e - m + d), np.zeros((1, len(states(4, L)))))


if __name__ == '__main__':
    G, ok = certificate('plane.json'), True
    for N, top in ((3, 14), (4, 13), (5, 12)):
        order, wrong, low = 0, 0, {.4725: 9., .6: 9.}
        for L in range(top + 1):
            h = H(N, L)
            d = len(h)
            K, base = np.zeros((d, d)), G[0][1][0, 0] * h
            for mu in range(L + 12):
                for t, (rows, g) in G.items():
                    if L - mu - t >= 0:
                        X = np.array([(T(N, L, mu) if mu <= L else np.zeros((len(states(N - 2, L - mu)), d))) if a == 'T'
                                      else F(N, L, a[0], a[1], mu) for a in rows])
                        K += np.einsum('aij,ab,bik->jk', X, g, X, optimize=True)
            if N <= 4:
                S = [sum((A(N, L, D, M).T @ A(N, L, D, M) for M in range(L - D + 1)), np.zeros((d, d))) for D in range(14)]
                for t, (rows, g) in G.items():
                    for i, a in enumerate(rows):
                        if a != 'T':
                            base += (g[i, i] + (2 * g[0, i] if t == 0 else 0)) * S[a[1]]
                other = base.copy()
                if N == 4:
                    for Q in range(L + 1):
                        n = L - Q
                        u = {x: amplitude(L, x, n - x, Q) for x in range(min(n, 13) + 1)}
                        for rows, g in G.values():
                            for i, a in enumerate(rows):
                                for j, b in enumerate(rows):
                                    if 'T' not in (a, b) and max(a[1], b[1]) <= n:
                                        v = rotation(a[0], b[0], n - b[1]) * g[i, j] * (u[a[1]].T @ u[b[1]])
                                        base += v
                                        other += (-1) ** (a[0] + b[0]) * v
                    wrong = max(wrong, abs(K - other).max())
                order = max(order, abs(K - base).max())
            for x in low:
                low[x] = min(low[x], np.linalg.eigvalsh(h @ h - K - x * h)[0])
        parts = [('H^2 - K >= 0.4725 H', low[.4725] > -1e-11)]
        if N <= 4:
            parts.insert(0, ('normal order exact to 1e-11', order < 1e-11))
            parts.append(('H^2 - K >= 0.6 H fails', low[.6] < -1e-2))
        if N == 4:
            parts.append(('wrong sign of the exchange is seen', wrong > 1e-2))
        ok &= all(v for _, v in parts)
        print(f'N = {N}, L <= {top}: ' + '; '.join(f'{name}: {"OK" if v else "FAIL"}' for name, v in parts), flush=True)
    print('RESULT check_plane', 'OK' if ok else 'FAIL')
