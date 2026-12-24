"""Thermal state of chains of 20 sites by imaginary-time evolution of the density matrix as a matrix product, in the order
(..,1 up,0 up | impurity | 0 down,1 down,..). No discretised bath. Floating point; Trotter step 0.1, bond dimension 24.
chi_loc: second difference of log Z in a field 0.04 on the impurity spin."""
import math
import os
import sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import chain, finish, memory
from ordered_basis import Impurity


def expm_sym(x):
    e, v = np.linalg.eigh(x)
    return (v * np.exp(e)) @ v.T


def model(n, t0, ef, J, field=0.):
    """Two-site terms; the central tensor carries (0 up, S, 0 down), the arms the sites n-1..1 and 1..n-1."""
    a, num, I2 = np.array([[0, 1.], [0, 0]]), np.diag([0, 1.]), np.eye(2)
    k = lambda x, y, z: np.kron(np.kron(x, y), z)
    sz, Sp, hop = np.diag([.5, -.5]), a, np.kron(a.T, a) + np.kron(a, a.T)
    f = k(a, Sp, a.T)
    Sz = np.diag(k(I2, sz, I2)).copy()
    centre = J / 2 * (f + f.T) + J * k(I2, sz, I2) @ (k(num, I2, I2) - k(I2, I2, num)) / 2
    centre = centre - ef * (k(num, I2, I2) + k(I2, I2, num)) - field * np.diag(Sz)
    left = -t0 * (np.kron(a.T, k(a, I2, I2)) + np.kron(a, k(a.T, I2, I2)))
    right = -t0 * (np.kron(k(I2, I2, a), a.T) + np.kron(k(I2, I2, a.T), a))
    c, N = n - 1, 2 * n - 1
    dims = [2] * c + [8] + [2] * c
    h = [None] * (N - 1)
    for j in range(c - 1):
        h[c - 2 - j] = h[c + 1 + j] = -hop
    h[c - 1], h[c] = left + np.kron(I2, centre) / 2, right + np.kron(centre, I2) / 2
    for i in range(N):
        if i < c:
            h[i] = h[i] - ef * np.kron(num, np.eye(dims[i + 1]))
        elif i > c:
            h[i - 1] = h[i - 1] - ef * np.kron(np.eye(dims[i - 1]), num)
    return N, c, dims, h, Sz


def evolve(m, betas, dt, chi):
    """{beta: (log Z, C_beta(beta/2))} and the total discarded weight."""
    N, c, dims, h, Sz = m
    G = [expm_sym(-dt / 2 * x) for x in h]
    A = [(np.eye(d) / math.sqrt(d))[None, :, :, None] for d in dims]
    logn, lost, out = sum(math.log(d) for d in dims), 0., {}

    def gate(i, right):
        nonlocal logn, lost
        l, p, a, _ = A[i].shape
        _, q, b, r = A[i + 1].shape
        th = np.tensordot(A[i], A[i + 1], (3, 0))
        th = np.tensordot(G[i].reshape(p, q, p, q), th, ((2, 3), (1, 3))).transpose(2, 0, 3, 1, 4, 5)
        M = th.reshape(l * p * a, q * b * r)
        wide = M.shape[0] <= M.shape[1]
        e, v = np.linalg.eigh(M @ M.T if wide else M.T @ M)
        e, v = e[::-1], v[:, ::-1]
        k = min(chi, max(1, int((e > 1e-15 * e.sum()).sum())))
        lost += max(0, 1 - e[:k].sum() / e.sum())
        v = v[:, :k]
        L, R = (v, v.T @ M) if wide else (M @ v, v.T)
        if right and not wide:
            L, T = np.linalg.qr(L)
            R = T @ R
        if not right and wide:
            Q, T = np.linalg.qr(R.T)
            L, R = L @ T.T, Q.T
        nr = np.linalg.norm(R if right else L)
        logn += 2 * math.log(nr)
        L, R = (L, R / nr) if right else (L / nr, R)
        A[i], A[i + 1] = L.reshape(l, p, a, k), R.reshape(k, q, b, r)
    marks = [int(round(b / 2 / dt)) for b in betas]
    for step in range(1, max(marks) + 1):
        for i in range(N - 1):
            gate(i, True)
        for i in range(N - 2, -1, -1):
            gate(i, False)
        if step in marks:
            memory()
            E = np.ones((1, 1))
            for i in range(c):
                X = np.tensordot(E, A[i], (1, 0))
                E = np.einsum("kpab,kpac->bc", X, A[i], optimize=True)
            X = np.tensordot(E, A[c] * (Sz[None, :, None, None] * Sz[None, None, :, None]), (1, 0))
            out[betas[marks.index(step)]] = (logn, float((X * A[c]).sum()))
    return out, lost


def table(name, n, t0, ef, J, betas, dt=.1, chi=24):
    f = .04
    o, lost = evolve(model(n, t0, ef, J), betas, dt, chi)
    o2, _ = evolve(model(n, t0, ef, J, f), betas, dt, chi)
    loc = [2 * (o2[b][0] - o[b][0]) / b / f ** 2 for b in betas]
    print("%s: discarded weight %.0e" % (name, lost))
    print("   beta              %s" % " ".join("%7g" % b for b in betas))
    print("   chi_loc           %s" % " ".join("%7.3f" % x for x in loc))
    print("   beta^2 C(beta/2)  %s" % " ".join("%7.3f" % (b * b * o[b][1]) for b in betas), flush=True)
    return loc


R2, betas = 2 ** .5, [1., 2., 4., 8., 12., 16.]
S = Impurity(4, "K")
exact = S.thermal(S.H(np.array([R2, 1, 1]), .6, 2.), chain(np.array([R2, 1, 1]), .6), [4.])[0][1]
short = table("control: 4 sites, J=2, E_F=0.6", 4, R2, .6, 2., [4.], .05, 26)[0]
print("   exact diagonalisation: chi_loc = %.3f" % exact)
table("half chain, 20 sites, J=2, E_F=0", 20, 1., 0., 2., betas)
table("ring (even channel), 20 sites, J=3, E_F=0", 20, R2, 0., 3., betas)
table("half chain, 20 sites, J=2, E_F=1.2", 20, 1., 1.2, 2., betas)
ferro = table("control: half chain, 20 sites, J=-1, E_F=0", 20, 1., 0., -1., betas)
finish(abs(exact - short) > 2e-3 or ferro[-1] < 3)
