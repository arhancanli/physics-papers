"""Hydrogen in the field F cos(Omega t), scaled units of the paper, floating point (this proves nothing).
   K = D_t + p^2 + a c'(t).p - b/|y|,  c'(t) = -sin(t) e_1,  dilated by exp(i beta); states with angular momentum 0 about the field axis.
Radial basis r^{l+1} exp(-z r) L_j^{(2l+1)}(2 z r), z = z0 exp(-i beta): the dilation sits in the complex number z only.
Harmonics exp(int), n = n0..n1, and l = 0..lmax with n + l of the parity of m (parity is conserved).

1. identities of Section 5:  2 P^2 + a X = b <W>,  d lambda / d b = -<W>,  d lambda / d a = X
2. widths: - Im lambda / a^{2m} for small a against pi |<psi_E, s>|^2 from the chain of Section 7
3. curves b(a) with Re lambda = lambda* fixed, computed from a = 0 to a = 3, and Im lambda on them (Figure 1)"""
import resource
import sys
import mpmath as mp
import numpy as np
from numpy.polynomial.laguerre import laggauss


def lag(jmax, alpha, x):
    out = [np.ones_like(x), 1 + alpha - x]
    for j in range(1, jmax):
        out.append(((2 * j + 1 + alpha - x) * out[j] - (j + alpha) * out[j - 1]) / (j + 1))
    return np.array(out[:jmax + 1])


class Model:
    def __init__(self, nr, lmax, n0, n1, m=1, z0=0.7, beta=0.35, only=None):
        self.zeta = z0 * np.exp(-1j * beta)
        x, w = laggauss(nr + lmax + 4)
        sw = np.sqrt(w)
        U, DU = [], []
        for l in range(lmax + 1):
            L = lag(nr - 1, 2 * l + 1, x)
            dL = np.vstack([0 * x, -lag(nr - 2, 2 * l + 2, x)]) if nr > 1 else 0 * L
            u = x**(l + 1) * L
            du = (l + 1) * u / x + x**(l + 1) * dL - u / 2
            nrm = np.sqrt((u * u / x) @ w)
            U.append(u * sw / nrm[:, None])
            DU.append(du * sw / nrm[:, None])
        self.ch = [(n, l) for n in range(n0, n1 + 1) for l in range(lmax + 1) if (n + l - m) % 2 == 0]
        if only:
            self.ch = [c for c in self.ch if c in only]
        self.nr, self.N = nr, nr * len(self.ch)
        self.S = [U[l] @ U[l].T for l in range(lmax + 1)]
        self.W = [(U[l] / x) @ U[l].T for l in range(lmax + 1)]
        self.P = [DU[l] @ DU[l].T + l * (l + 1) * (U[l] / x**2) @ U[l].T for l in range(lmax + 1)]
        self.up = [(l + 1) / np.sqrt((2 * l + 1) * (2 * l + 3)) * U[l + 1] @ (DU[l] - (l + 1) * U[l] / x).T for l in range(lmax)]
        self.dn = [(l + 1) / np.sqrt((2 * l + 1) * (2 * l + 3)) * U[l] @ (DU[l + 1] + (l + 1) * U[l + 1] / x).T for l in range(lmax)]

    def shifted(self, a, b, guess):
        """K - guess * overlap; c'.p couples n-1 -> n with +(1/2) d_1 and n+1 -> n with -(1/2) d_1."""
        s, nr = 2 * self.zeta, self.nr
        H = np.zeros((self.N, self.N), complex)
        for i, (n, l) in enumerate(self.ch):
            ii = slice(i * nr, (i + 1) * nr)
            H[ii, ii] = (n - guess) * self.S[l] / s + self.P[l] * s - b * self.W[l]
            for k, (n2, l2) in enumerate(self.ch):
                if abs(n - n2) == 1 and abs(l - l2) == 1:
                    H[ii, k * nr:(k + 1) * nr] = a * 0.5 * (n - n2) * (self.up[l2] if l == l2 + 1 else self.dn[l])
        return H

    def overlap(self, v):
        """overlap matrix times v (block diagonal)."""
        c = v.reshape(len(self.ch), self.nr)
        return np.concatenate([self.S[l] @ c[i] for i, (n, l) in enumerate(self.ch)]) / (2 * self.zeta)

    def eig(self, a, b, guess, v=None, it=6):
        """inverse iteration near guess; bilinear Rayleigh quotient, because the matrix is complex symmetric."""
        A = np.linalg.inv(self.shifted(a, b, guess))
        v = np.random.default_rng(0).standard_normal(self.N) + 0j if v is None else v
        mu = 0
        for _ in range(it):
            Sv = self.overlap(v)
            w = A @ Sv
            mu = (w @ Sv) / (v @ Sv)
            v = w / np.sqrt(w @ self.overlap(w))
        return guess + 1 / mu, v

    def means(self, v):
        """bilinear means of p^2, W and of c'.p (coefficient of a)."""
        s, nr = 2 * self.zeta, self.nr
        c = v.reshape(len(self.ch), nr)
        P = sum(c[i] @ (self.P[l] * s) @ c[i] for i, (n, l) in enumerate(self.ch))
        W = sum(c[i] @ self.W[l] @ c[i] for i, (n, l) in enumerate(self.ch))
        X = 0
        for i, (n, l) in enumerate(self.ch):
            for k, (n2, l2) in enumerate(self.ch):
                if abs(n - n2) == 1 and abs(l - l2) == 1:
                    X += 0.5 * (n - n2) * c[i] @ (self.up[l2] if l == l2 + 1 else self.dn[l]) @ c[k]
        return P, W, X


def golden(m, b, nq=400):
    """pi |<psi_E, s>|^2 for the ground state and m = 1, 2 from the chain, on the real axis (midpoint rule and mpmath Coulomb functions)."""
    g = b / 2
    lam = m - g * g
    q = np.sqrt(lam)
    r = (np.arange(nq * 10) + 0.5) * (40 / g) / (nq * 10)
    h = r[1] - r[0]
    u0 = 2 * g**1.5 * r * np.exp(-g * r)
    pick = slice(None, None, 10)

    def coul(l, rr):
        return np.array([float(mp.coulombf(l, -b / (2 * q), q * t)) for t in rr]) / np.sqrt(np.pi * q)

    if m == 1:
        s = {1: 0.5 / np.sqrt(3) * (-g) * u0}
    else:  # u1 = (h - (lam - 1))^{-1} (source) for l = 1, three-point formula and one Richardson step
        def u1(M):
            x = (np.arange(M) + 0.5) * (40 / g) / M
            d = x[1] - x[0]
            src = 0.5 / np.sqrt(3) * (-g) * 2 * g**1.5 * x * np.exp(-g * x)
            di = 2 / d**2 + 2 / x**2 - b / x - (lam - 1)
            di[0] += 1 / d**2  # odd reflection at r = 0
            off = -1 / d**2
            c, y = np.zeros(M), np.zeros(M)
            c[0], y[0] = off / di[0], src[0] / di[0]
            for i in range(1, M):
                t = di[i] - off * c[i - 1]
                c[i], y[i] = off / t, (src[i] - off * y[i - 1]) / t
            for i in range(M - 2, -1, -1):
                y[i] -= c[i] * y[i + 1]
            return x, y
        x1, y1 = u1(nq * 10)
        x2, y2 = u1(nq * 30)
        u = y2[1::3] + (y2[1::3] - y1) / 8
        d = np.gradient(u, h, edge_order=2)
        s = {2: 0.5 * 2 / np.sqrt(15) * (d - 2 * u / r), 0: 0.5 / np.sqrt(3) * (d + u / r)}
    return {l: np.pi * (np.sum(coul(l, r[pick]) * v[pick]) * 10 * h)**2 for l, v in s.items()}


if __name__ == "__main__":
    ok = True
    print("1. identities (complex means, dilated operator)")
    M = Model(18, 5, -4, 5)
    for a, b, g in [(0.3, 1.6, 0.36), (0.9, 1.6, 0.35 - 0.05j), (0.3, 1.2, 0.64)]:
        lam, v = M.eig(a, b, g)
        lam, v = M.eig(a, b, lam + 1e-6, v)
        P, W, X = M.means(v)
        e = 1e-3
        db = (M.eig(a, b + e, lam + 1e-5, v)[0] - M.eig(a, b - e, lam + 1e-5, v)[0]) / (2 * e)
        da = (M.eig(a + e, b, lam + 1e-5, v)[0] - M.eig(a - e, b, lam + 1e-5, v)[0]) / (2 * e)
        r = (abs(2 * P + a * X - b * W), abs(db + W), abs(da - X))
        ok &= max(r) < 2e-3 and lam.imag < 0
        print(f"  a={a} b={b} lambda={lam.real:.6f}{lam.imag:+.6f}i  |2P2+aX-bW|={r[0]:.1e}  |dl/db+W|={r[1]:.1e}  |dl/da-X|={r[2]:.1e}", flush=True)
    print("2. widths for small a, ground state")
    M = Model(26, 3, -1, 3)
    C = sum(golden(1, 1.6).values())
    w = [-M.eig(a, 1.6, 0.36 + 1e-6)[0].imag / a**2 for a in (0.2, 0.1, 0.05)]
    ok &= abs(w[-1] / C - 1) < 0.01
    print("  m=1, b=1.6: -Im lambda/a^2 at a = 0.2, 0.1, 0.05:", " ".join(f"{x:.5f}" for x in w), f" from the chain: {C:.5f}", flush=True)
    G = golden(2, 2.4)
    for name, only, c in [("all paths", None, sum(G.values())), ("top path only", [(2, 0), (1, 1), (0, 2), (3, 1), (2, 2)], G[2])]:
        M = Model(26, 3, -1, 4, m=2, z0=0.9, only=only)
        w = [-M.eig(a, 2.4, 0.56 + 1e-6)[0].imag / a**4 for a in (0.1, 0.05, 0.025)]
        ex = w[2] + (w[2] - w[1]) / 3
        ok &= abs(ex / c - 1) < 0.02
        print(f"  m=2, b=2.4, {name}: -Im lambda/a^4 at a = 0.1, 0.05, 0.025:", " ".join(f"{x:.5f}" for x in w), f" extrapolated {ex:.5f}, from the chain: {c:.5f}", flush=True)
    print("3. curves of constant Re lambda, ground state branch: a, b, -Im lambda (basis A), relative change of -Im lambda in basis B")
    A, B = Model(20, 5, -5, 5), Model(17, 4, -4, 4, z0=0.8, beta=0.3)
    for target in (0.2, 0.4, 0.6, 0.8):
        b, lam, v = 2 * np.sqrt(1 - target), target, None
        for a in np.round(np.arange(0.1, 3.01, 0.1), 2):
            for _ in range(8):  # Newton steps in b with d(Re lambda)/db = -Re<W>
                lam, v = A.eig(a, b, lam + 1e-7, v, it=4)
                step = (lam.real - target) / A.means(v)[1].real
                b += step
                if abs(step) < 1e-9:
                    break
            other = B.eig(a, b, lam + 1e-7, None, it=8)[0]
            ok &= lam.imag < 0
            print(f"  C {target} {a:.1f} {b:.6f} {-lam.imag:.4e} {abs(other.imag / lam.imag - 1):.1e}", flush=True)
    print("memory %d MB" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6))
    print("RESULT ok" if ok else "RESULT FAIL")
