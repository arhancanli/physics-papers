"""Shared formulas of the paper for a finite list of atoms: G, T, the bare pair h_2 and the operator P of Models A and B (floating point)."""
import numpy as np
from scipy.linalg import solve_sylvester


class Atoms:
    def __init__(self, sites, te, th, omega, d, v0):
        X = np.array(sites, float); n = len(X); self.n = n; self.X = X
        self.te, self.th, self.omega, self.d, self.v0 = te, th, omega, d, v0
        r = X[:, None] - X[None]; dist = np.sqrt((r**2).sum(-1)); inv = np.where(dist > 0, 1/np.where(dist > 0, dist, 1), 0)
        self.inv = inv
        self.G = r*inv[..., None]**3                                       # G[y,x] = G(y-x)
        self.T = (np.eye(3) - 3*r[..., None]*r[..., None, :]*inv[..., None, None]**2)*inv[..., None, None]**3
        self.near = np.abs(dist - 1) < 1e-9
        self.minus_laplace = 6*np.eye(n) - self.near                        # -Delta with hard walls
        one = np.eye(n)
        self.kin = te*np.kron(self.minus_laplace, one) + th*np.kron(one, self.minus_laplace)   # index x*n+z
        self.x = np.repeat(np.arange(n), n); self.z = np.tile(np.arange(n), n)
        self.V = np.where(self.x == self.z, v0, inv[self.x, self.z])

    def h2(self, lam):
        return self.kin - lam*np.diag(self.V)

    def f(self, y):
        return self.d*(self.G[y][self.z] - self.G[y][self.x])               # shape (n^2, 3)

    def P_A(self):
        e, U = np.linalg.eigh(self.kin); den = 1/(self.omega + e[:, None] - e[None]); P = 0
        for y in range(self.n):
            for k in range(3):
                F = np.diag(self.f(y)[:, k]); eta = U@((U.T@F@U)*den)@U.T; P = P + (F@eta + eta.T@F)/2
        return P

    def P_B(self):
        N = self.n**2; one = np.eye(N); w = self.omega; P = np.zeros((N, N))
        for y in range(self.n):
            D = np.diag((self.z != y)*1.0); A = w*one + D@self.kin@D
            for k in range(3):
                F = D@np.diag(self.f(y)[:, k]); eta = solve_sylvester(A, -self.kin, F); P += (F@eta + eta.T@F)/2
        for y in range(self.n):
            for u in range(self.n):
                if u == y: continue
                D = np.diag(((self.z != y) & (self.z != u))*1.0); unit = solve_sylvester(2*w*one + D@self.kin@D, -self.kin, D)
                t2 = self.d**4*(self.T[y, u]**2).sum()                      # d^4 tr T^2; zeta^B = -d^2 T unit, beta = d^2 T b, r = d^2 T s
                b = one/(2*w) - unit; s = (one - D)@(one - self.kin@unit)
                P += -t2*(b + b.T)/2 + t2*(s.T@b + b.T@s)/4
        return P


def lowest(M):
    return np.linalg.eigvalsh(M)[0]
