"""Common parts: random fields, hopping matrices, quark operators on a torus with axes (s, time, x, y).
Axis s is reflected; quarks are antiperiodic along s; each time link carries the phase exp(i alpha / N_t).
Matrices act on (spin) x (site) x (colour); spin basis: gamma_s = diag(1,1,-1,-1), gamma_5 = [[0,1],[1,0]]."""
import itertools, resource, sys
import numpy as np

dg = lambda A: A.conj().T
SIG = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1.0 + 0j, -1.0])]
Z2, I2 = np.zeros((2, 2)), np.eye(2)
GAM = [np.diag([1, 1, -1, -1]).astype(complex)] + [np.block([[Z2, -1j * c], [1j * c, Z2]]) for c in SIG]
G5 = np.block([[Z2, I2], [I2, Z2]]).astype(complex)


def rss():
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1e6 if sys.platform == "darwin" else 1e3)


def rel(a, b):
    a, b = np.asarray(a), np.asarray(b)
    return float(abs(a - b).max() / max(abs(b).max(), 1e-300))


def unitary(rng, n, special):
    q, r = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    q = q * (np.diag(r) / abs(np.diag(r)))
    return q / np.linalg.det(q) ** (1 / n) if special else q


class Torus:
    def __init__(self, dims, nc):
        self.dims, self.nc = tuple(dims), nc
        self.sites = list(itertools.product(*map(range, dims)))
        self.ix = {x: i for i, x in enumerate(self.sites)}
        self.n = len(self.sites) * nc

    def shift(self, x, ax, d=1):
        return tuple((x[k] + d) % self.dims[k] if k == ax else x[k] for k in range(4))

    def random_field(self, rng, special=True, axial=True):
        """axial=False: the links along s are 1 (gauge V = 1, closure included)."""
        U = [{x: unitary(rng, self.nc, special) for x in self.sites} for _ in range(4)]
        if not axial:
            U[0] = {x: np.eye(self.nc, dtype=complex) for x in self.sites}
        return U

    def reflect(self, U):
        """s -> 1 - s: links inside the slices are copied, links along s are reversed."""
        th = lambda x: ((1 - x[0]) % self.dims[0],) + x[1:]
        return [{x: (dg(U[0][self.shift(th(x), 0, -1)]) if a == 0 else U[a][th(x)]) for x in self.sites} for a in range(4)]

    def theta(self):
        """site matrix of psi(s) -> psi(1-s) with the extension psi(s+N) = -psi(s)."""
        T, N = np.zeros((len(self.sites),) * 2), self.dims[0]
        for x in self.sites:
            T[self.ix[x], self.ix[((1 - x[0]) % N,) + x[1:]]] = 1.0 if x[0] <= 1 else -1.0
        return np.kron(T, np.eye(self.nc))

    def hops(self, U, alpha):
        out, c = [], self.nc
        for a in range(4):
            T = np.zeros((self.n, self.n), complex)
            for x in self.sites:
                ph = -1.0 if (a == 0 and x[0] == self.dims[0] - 1) else (np.exp(1j * alpha / self.dims[1]) if a == 1 else 1.0)
                i, j = self.ix[x] * c, self.ix[self.shift(x, a)] * c
                T[i:i + c, j:j + c] += ph * U[a][x]
            out.append(T)
        return out

    def sign(self, f):
        return np.kron(np.diag([(-1.0) ** f(x) for x in self.sites]), np.eye(self.nc))

    def staggered(self, U, m, alpha):
        t = self.hops(U, alpha)
        return m * np.eye(self.n) + sum(0.5 * self.sign(lambda x, a=a: sum(x[:a])) @ (t[a] - dg(t[a])) for a in range(4))

    def wilson(self, U, M, mu, alpha):
        """one flavour: M - W/2 + i mu gamma_5"""
        t = self.hops(U, alpha)
        A = np.kron(M * np.eye(4) + 1j * mu * G5, np.eye(self.n))
        for a in range(4):
            A = A - 0.5 * (np.kron(np.eye(4) - GAM[a], t[a]) + np.kron(np.eye(4) + GAM[a], dg(t[a])))
        return A
