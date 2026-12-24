"""Impurity chains in the order (n-1..0 up | impurity | 0..n-1 down), stored by occupation numbers (program two).
All hops and the spin flip join neighbours in this order, so no fermion sign appears. Spectra by blocks (N, S^z)."""
import math
import numpy as np
import scipy.sparse as sp
from common import memory


def arm(n):
    d = 1 << n
    occ = np.array([[(k >> j) & 1 for k in range(d)] for j in range(n)], float)
    hops = []
    for j in range(n - 1):
        r, c = [], []
        for k in range(d):
            if (k >> j) & 1 and not (k >> (j + 1)) & 1:
                k2 = k ^ (1 << j) ^ (1 << (j + 1))
                r += [k2, k]
                c += [k, k2]
        hops.append(sp.csr_matrix((np.ones(len(r)), (r, c)), shape=(d, d)))
    c = [k for k in range(d) if k & 1]
    a0 = sp.csr_matrix((np.ones(len(c)), ([k ^ 1 for k in c], c)), shape=(d, d))
    return occ, hops, a0


class Impurity:
    """kind 'K': spin 1/2 with exchange J;  kind 'A': level d with hybridisation V, energy ed, repulsion U."""

    def __init__(self, n, kind):
        self.n, self.kind = n, kind
        occ, hops, a0 = arm(n)
        d, D = 1 << n, 2 if kind == "K" else 4
        I, ID = sp.identity(d, format="csr"), sp.identity(D, format="csr")
        op = lambda a, b, c: sp.kron(sp.kron(a, b), c, format="csr")
        vec = lambda a, b, c: np.kron(np.kron(a, b), c)
        o, oD = np.ones(d), np.ones(D)
        self.nu = [vec(occ[j], oD, o) for j in range(n)]
        self.nd = [vec(o, oD, occ[j]) for j in range(n)]
        self.hop = [op(h, ID, I) + op(I, ID, h) for h in hops]
        N, twice = sum(self.nu) + sum(self.nd), sum(self.nu) - sum(self.nd)
        if kind == "K":
            self.Sz = vec(o, np.array([.5, -.5]), o)
            Sp = sp.csr_matrix([[0, 1.], [0, 0]])
            f = op(a0, Sp, a0.T)
            self.flip, self.Sm = f + f.T, op(I, Sp.T, I)
            self.exch = .5 * self.Sz * (self.nu[0] - self.nd[0])
            twice = twice + 2 * self.Sz
        else:
            self.x, self.y = vec(o, np.array([0, 0, 1., 1]), o), vec(o, np.array([0, 1., 0, 1]), o)
            self.Sz = .5 * (self.x - self.y)
            au, ad = np.kron([[0, 1.], [0, 0]], np.eye(2)), np.kron(np.eye(2), [[0, 1.], [0, 0]])
            f = op(a0.T, sp.csr_matrix(au), I) + op(I, sp.csr_matrix(ad), a0.T)
            self.hyb = f + f.T
            N, twice = N + self.x + self.y, twice + self.x - self.y
        self.twice = twice
        label = np.rint(N * 100 + twice).astype(int)
        self.blocks = [np.where(label == q)[0] for q in np.unique(label)]

    def H(self, t, ef, J=0, V=0, ed=0, U=0, y=None):
        """Returns (sparse off-diagonal part, diagonal)."""
        y = np.zeros(self.n) if y is None else y
        M = sum((-t[j] * (1 + y[j]) * self.hop[j] for j in range(self.n - 1)), 0 * sp.identity(len(self.Sz), format="csr"))
        dg = -ef * (sum(self.nu) + sum(self.nd))
        if self.kind == "K":
            return (M + J / 2 * self.flip).tocsr(), dg + J * self.exch
        return (M - V * self.hyb).tocsr(), dg + ed * (self.x + self.y) + U * self.x * self.y

    def W(self, u):
        return u[0] * self.Sz + .5 * sum(u[j] * (self.nu[j] - self.nd[j]) for j in range(self.n))

    def log_trace(self, H, b, extra=0):
        M, dg = H[0], H[1] + extra
        e = np.concatenate([np.linalg.eigvalsh(M[np.ix_(k, k)].toarray() + np.diag(dg[k])) for k in self.blocks])
        return -b * e.min() + math.log(np.exp(-b * (e - e.min())).sum())

    def thermal(self, H, h1, betas):
        """(correlation at beta/2, local susceptibility, impurity susceptibility in the uniform field) for each beta."""
        M, dg = H

        def block(k):
            B = M[np.ix_(k, k)].toarray()
            B[np.arange(len(k)), np.arange(len(k))] += dg[k]
            return B
        e0 = min(np.linalg.eigvalsh(block(k))[0] for k in self.blocks)
        Z, corr, chi, s2 = (np.zeros(len(betas)) for _ in range(4))
        for k in self.blocks:  # one block after the other, nothing is stored
            e, U = np.linalg.eigh(block(k))
            m, x = self.twice[k[0]] / 2, e - e0
            v = U.T @ (self.Sz[k][:, None] * U)
            del U
            v *= v
            for i, b in enumerate(betas):
                p, q = np.exp(-b * x), np.exp(-b * x / 2)
                Z[i], corr[i], s2[i] = Z[i] + p.sum(), corr[i] + q @ v @ q, s2[i] + m * m * p.sum()
                for a in range(0, len(x), 64):  # strips of 64 rows, to keep the memory small
                    d = x[None, :] - x[a:a + 64, None]
                    flat = abs(d) * b < 1e-6
                    r = np.where(flat, b * p[a:a + 64, None], (p[a:a + 64, None] - p[None, :]) / np.where(flat, 1, d))
                    chi[i] += (v[a:a + 64] * r).sum()
            del v
        f = [1 / (1 + np.exp(np.clip(b * np.linalg.eigvalsh(h1), -700, 700))) for b in betas]
        memory()
        return [(corr[i] / Z[i], chi[i] / Z[i], b * (s2[i] / Z[i] - .5 * (f[i] * (1 - f[i])).sum())) for i, b in enumerate(betas)]


def annihilators(S):
    """Dense annihilators of the bath orbitals with the fermion signs of the order; keys (0 up / 1 down, j)."""
    n, D, d, ops = S.n, 2 if S.kind == "K" else 4, 1 << S.n, {}
    kk = np.arange(d)
    parity = sp.diags([(-1.) ** bin(k).count("1") for k in kk])
    for j in range(n):
        c = [k for k in kk if (k >> j) & 1]
        r = [k ^ (1 << j) for k in c]
        up = [(-1.) ** bin(k >> (j + 1)).count("1") for k in c]
        dn = [(-1.) ** bin(k & ((1 << j) - 1)).count("1") for k in c]
        ops[0, j] = sp.kron(sp.kron(sp.csr_matrix((up, (r, c)), shape=(d, d)), sp.identity(D)), sp.identity(d)).toarray()
        ops[1, j] = sp.kron(sp.kron(parity, sp.identity(D)), sp.csr_matrix((dn, (r, c)), shape=(d, d))).toarray()
    return ops
