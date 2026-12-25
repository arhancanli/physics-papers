"""Exact transfer operator along a space axis s; the slice is the time circle (N_t sites). Gluon group Z_n, quark Fock space.
(1) Tr (Pi K Q)^2 against the sum over ALL gluon fields with two steps, determinants computed from the full operator D.
(2) A = Pi H is Hermitian and ||A^N||_1 / Tr A^N = 1 for N = 2, 4, 8; for a REAL isospin chemical potential both fail.
(3) the bound of Lemma 4.2 for an odd insertion in one of the models."""
import itertools, sys
import numpy as np
from lattice import dg, rss

SIG1 = np.array([[0, 1], [1, 0]], complex)


def second_quantise(K):
    d = K.shape[0]
    occ = [[j for j in range(d) if (b >> j) & 1] for b in range(2 ** d)]
    R = np.zeros((2 ** d, 2 ** d), complex)
    by = {}
    for a, o in enumerate(occ):
        by.setdefault(len(o), []).append(a)
    for p, l in by.items():
        if p == 0:
            R[l[0], l[0]] = 1
            continue
        ii = np.array([occ[a] for a in l])
        R[np.ix_(l, l)] = np.linalg.det(K[ii[:, None, :, None], ii[None, :, None, :]].reshape(-1, p, p)).reshape(len(l), len(l))
    return R


class Model:
    """fields: list of dicts; staggered {'m','a'}; Wilson {'M','a'}; twisted doublet {'M','mu','a'}; 'a' may be complex (real chemical potential)."""

    def __init__(self, n, Nt, beta, fields):
        self.n, self.Nt, self.fields = n, Nt, fields
        self.w = np.exp(2j * np.pi / n)
        self.conf = list(itertools.product(range(n), repeat=Nt))
        self.ix = {g: i for i, g in enumerate(self.conf)}
        k = np.array([[np.exp(beta * np.cos(2 * np.pi * (a - b) / n)) for b in range(n)] for a in range(n)])
        ev, u = np.linalg.eigh(k)
        r = u @ np.diag(np.sqrt(ev)) @ u.T
        self.K, self.S = np.eye(1), np.eye(1)
        for _ in range(Nt):
            self.K, self.S = np.kron(self.K, k), np.kron(self.S, r)
        self.loop = np.exp(0.3 * np.cos(2 * np.pi * (np.arange(n) - 0.4) / n))         # a real weight of the time loop, not even
        self.build()

    def hop(self, g, a):
        T, Tb = np.zeros((self.Nt,) * 2, complex), np.zeros((self.Nt,) * 2, complex)
        for t in range(self.Nt):
            T[t, (t + 1) % self.Nt] += self.w ** g[t] * np.exp(1j * a / self.Nt)
            Tb[(t + 1) % self.Nt, t] += self.w ** (-g[t]) * np.exp(-1j * a / self.Nt)
        return T, Tb

    def slice(self, f, g):
        """returns the Fock operator Qf(U_s) and the slice block of D"""
        T, Tb = self.hop(g, f["a"])
        I, eps = np.eye(self.Nt), np.diag([(-1.0) ** t for t in range(self.Nt)])
        if "m" in f:
            X = f["m"] * I + 0.5 * (T - Tb)
            return second_quantise(np.block([[-2 * eps @ X, eps], [eps, 0 * I]])), None
        nf = 2 if "mu" in f else 1
        J = np.eye(2 * nf)
        B = np.kron(J, f["M"] * I - 0.5 * (T + Tb))
        c = np.kron(-0.5j * np.kron(SIG1, np.eye(nf)), T - Tb)
        t3 = 1j * f["mu"] * np.kron(np.kron(np.eye(2), np.diag([1.0, -1.0])), I) if nf == 2 else 0
        C, Cs = c + t3, c - t3
        d = B.shape[0]
        b, u = np.linalg.eigh(B)                                       # det(B) Gamma(diag(B^-1, B)) without inverting B
        occ = lambda i: np.array([(s >> i) & 1 for s in range(2 ** (2 * d))])
        diag = np.ones(2 ** (2 * d))
        for i in range(d):
            diag = diag * (b[i] + (1 - b[i]) * occ(i)) * (1 + (b[i] - 1) * occ(d + i))
        Gu = second_quantise(np.kron(np.eye(2), u))
        mid = Gu @ (diag[:, None] * dg(Gu))
        L = second_quantise(np.block([[np.eye(d), 0 * B], [-Cs, np.eye(d)]]))
        R = second_quantise(np.block([[np.eye(d), -C], [0 * B, np.eye(d)]]))
        return L @ mid @ R, np.block([[B, C], [-Cs, B]])

    def gauge(self, v, g):
        return tuple((v[x] + g[x] - v[(x + 1) % self.Nt]) % self.n for x in range(self.Nt))

    def build(self):
        ng = len(self.conf)
        ops = [[self.slice(f, g) for f in self.fields] for g in self.conf]
        self.block = [[o[1] for o in op] for op in ops]
        q = []
        for i, g in enumerate(self.conf):
            X = np.eye(1)
            for o in ops[i]:
                X = np.kron(X, o[0])
            q.append(self.loop[sum(g) % self.n] * X)
        nf = self.nf = q[0].shape[0]
        self.H = np.zeros((ng * nf,) * 2, complex)
        for i in range(ng):
            for j in range(ng):
                self.H[i * nf:(i + 1) * nf, j * nf:(j + 1) * nf] = sum(self.S[i, l] * self.S[l, j] * q[l] for l in range(ng)) / ng
        self.Pi = np.zeros_like(self.H)
        for v in self.conf:
            X = np.eye(1)
            for f in self.fields:
                mult = 2 if "m" in f else (8 if "mu" in f else 4)
                X = np.kron(X, self.w ** (sum(v) * mult // 2) * second_quantise(np.kron(np.eye(mult), np.diag([self.w ** (-x) for x in v]))))
            for j, g in enumerate(self.conf):
                i = self.ix[self.gauge(v, g)]
                self.Pi[j * nf:(j + 1) * nf, i * nf:(i + 1) * nf] += X / ng
        self.A = self.Pi @ self.H

    def det(self, k, f, gs, vs):
        Nt, N = self.Nt, len(gs)
        if "m" in f:
            A = np.zeros((N * Nt,) * 2, complex)
            for s in range(N):
                T, Tb = self.hop(gs[s], f["a"])
                r, z = (s + 1) % N, -1 if s == N - 1 else 1
                h = 0.5 * z * np.diag([self.w ** v for v in vs[s]])
                A[s * Nt:(s + 1) * Nt, s * Nt:(s + 1) * Nt] += f["m"] * np.eye(Nt) + (-1) ** s * 0.5 * (T - Tb)
                A[s * Nt:(s + 1) * Nt, r * Nt:(r + 1) * Nt] += h
                A[r * Nt:(r + 1) * Nt, s * Nt:(s + 1) * Nt] -= dg(h)
            return np.linalg.det(A) * 2.0 ** (N * Nt)
        nf = 2 if "mu" in f else 1
        d = 2 * nf * Nt
        A = np.zeros((2 * d * N,) * 2, complex)
        for s in range(N):
            o, q, z = 2 * d * s, 2 * d * ((s + 1) % N), -1 if s == N - 1 else 1
            h = z * np.kron(np.eye(2 * nf), np.diag([self.w ** v for v in vs[s]]))
            A[o:o + 2 * d, o:o + 2 * d] += self.block[self.ix[gs[s]]][k]
            A[o + d:o + 2 * d, q + d:q + 2 * d] -= h
            A[q:q + d, o:o + d] -= dg(h)
        return np.linalg.det(A)

    def brute(self):
        """sum over all fields with two steps"""
        Z, im, mn, mx, ng = 0, 0, 1e300, 0, len(self.conf)
        for g0, g1, v0, v1 in itertools.product(self.conf, repeat=4):
            d = np.prod([self.det(k, f, [g0, g1], [v0, v1]) for k, f in enumerate(self.fields)])
            im, mn, mx = max(im, abs(d.imag)), min(mn, d.real), max(mx, abs(d))
            Z += self.loop[sum(g0) % self.n] * self.loop[sum(g1) % self.n] * self.K[self.ix[g0], self.ix[self.gauge(v0, g1)]] * self.K[self.ix[g1], self.ix[self.gauge(v1, g0)]] * d
        return Z / ng ** 4, im / mx, mn / mx

    def quotients(self, Ns=(2, 4, 8)):
        X, out, N = self.A / np.linalg.norm(self.A, 2), [], 1
        while N < max(Ns):
            X, N = X @ X, 2 * N
            sv = np.linalg.svd(X, compute_uv=False).sum()
            if N in Ns:
                out.append(sv / np.trace(X).real)
            X = X / np.linalg.norm(X, 2)
        return out


def main():
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    pi, ok = np.pi, True
    I = lambda mu: [dict(m=0.3, a=pi - 1j * mu), dict(m=0.3, a=pi + 1j * mu)]      # mu = real isospin chemical potential times N_t
    cases = [
        ("(S) thermal", True, 3, 2, 0.7, [dict(m=0.1, a=pi)]),
        ("(S) imaginary chemical potential 1.0", True, 3, 2, 0.7, [dict(m=0.1, a=pi + 1.0)]),
        ("(S) periodic time circle, m = 0", True, 3, 2, 2.0, [dict(m=0.0, a=0.0)]),
        ("(S) imaginary isospin 0.8, masses 0.3 and 0.5", True, 2, 2, 0.7, [dict(m=0.3, a=pi + 0.8), dict(m=0.5, a=pi - 0.8)]),
        ("(S) REAL isospin 0.2", False, 2, 2, 0.7, I(0.2)),
        ("(S) REAL isospin 1.0", False, 2, 2, 0.7, I(1.0)),
        ("(W) M = 4.5", True, 3, 1, 0.7, [dict(M=4.5, a=pi)]),
        ("(W) M = 4.2, angle 0.6", True, 2, 2, 0.7, [dict(M=4.2, a=0.6)]),
        ("(T) M = 3.3, mu = 0.2", True, 3, 1, 0.7, [dict(M=3.3, mu=0.2, a=pi)]),
        ("(T) M = 0.5, mu = 0.1, angle pi/3: B singular in one slice", True, 3, 1, 0.7, [dict(M=0.5, mu=0.1, a=pi / 3)]),
        ("(T) M = 0, mu = 0.1", True, 3, 1, 0.7, [dict(M=0.0, mu=0.1, a=pi)]),
    ]
    for name, herm, n, Nt, beta, fields in cases:
        m = Model(n, Nt, beta, fields)
        Z, im, mn = m.brute()
        e = abs(Z / np.trace(m.A @ m.A) - 1)
        h = abs(m.A - dg(m.A)).max() / abs(m.A).max()
        q = m.quotients()
        good = e < 1e-9 and mn > -1e-12 and im < 1e-9 and ((h < 1e-11 and max(q) - 1 < 1e-9) if herm else (h > 1e-4 and min(q) - 1 > 1e-6))
        ok &= good
        print("%-60s sum/trace-1 %.0e | A-A* %.0e | norm quotient-1 (N=2,4,8) %s | min det/max det %.0e %s" % (name, e, h, " ".join("%.1e" % (x - 1) for x in q), mn, "" if good else "BAD"))
        if name == "(T) M = 0, mu = 0.1":
            # odd insertion: real antisymmetric kernel on the slice variable, tensor 1 on Fock space
            ng, sv = len(m.conf), np.linalg.inv(m.S)
            p = rng.normal(size=(ng, ng))
            Y = sv @ (p - p.T) @ sv
            Y, E = Y / np.linalg.norm(Y, 2), np.ones((ng, ng)) / ng
            G = sv @ (np.eye(ng) + 0.5 * (E + E.T)) @ sv                 # an even (Hermitian) insertion of norm 1, for comparison
            G = G / np.linalg.norm(G, 2)
            res = []
            A = m.A / np.linalg.norm(m.A, 2)
            for lam in (-0.6, -0.2, 0.2, 0.6):
                for ins in (Y, G):
                    X = np.kron(np.eye(ng) + lam * ins, np.eye(m.nf)) @ A
                    N = 8
                    res.append(abs(np.trace(np.linalg.matrix_power(X, N)) / np.trace(np.linalg.matrix_power(A, N))) / (1 + lam ** 2) ** (N / 2))
            good = max(res[0::2]) <= 1 + 1e-12 and max(res[1::2]) > 1
            ok &= good
            print("   Lemma 4.2, N = 8, lambda = -0.6, -0.2, 0.2, 0.6: left side / bound, odd insertion %s; even insertion %s" % (" ".join("%.3f" % x for x in res[0::2]), " ".join("%.3f" % x for x in res[1::2])))
    print("RESULT", "ok" if ok else "FAIL")
    print("memory %.0f MB" % rss(), file=sys.stderr)


if __name__ == "__main__":
    main()
