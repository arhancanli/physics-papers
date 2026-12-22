"""Lattices, hopping matrices and parities used by the three check programs.

Conventions of the paper.  Colours are 1, 2, 3.  A gauge field u is stored as a dictionary {bond number: +1 or -1}
for the orientation (j, k) in which the bond is listed.  The one-flavour matrix is A[j,k] = -2 J_jk u_jk on bonds and
A[j,l] = 2 kappa eps(a,c,b) u_jk u_kl on paths j-k-l, where a, c are the colours of jk, kl and b is the third colour.
"""
import numpy as np

EPS = {(1, 2, 3): 1, (2, 3, 1): 1, (3, 1, 2): 1, (2, 1, 3): -1, (3, 2, 1): -1, (1, 3, 2): -1}


class Lattice:
    """bonds: list of (j, k, colour, kind); kind 'o' = outer bond (j up, k down), 't' = triangle bond, 'h' = honeycomb bond (j up, k down)."""

    def __init__(self, kind, L1, L2, shear=0):
        self.kind, self.L1, self.L2 = kind, L1, L2
        cell = lambda i, j: ((i - shear * (j // L2)) % L1) + L1 * (j % L2)
        M = L1 * L2
        self.cells = M
        self.bonds, self.triangles = [], []
        if kind == "star":
            self.N = 6 * M
            site = lambda c, down, col: 6 * c + 3 * down + col - 1
            for j in range(L2):
                for i in range(L1):
                    c = cell(i, j)
                    for down in (0, 1):
                        t = [site(c, down, 1), site(c, down, 3), site(c, down, 2)]          # counterclockwise
                        self.triangles.append(t)
                        self.bonds += [(t[0], t[1], 2, "t"), (t[1], t[2], 1, "t"), (t[2], t[0], 3, "t")]
                    self.bonds += [(site(c, 0, 1), site(cell(i, j - 1), 1, 1), 1, "o"),
                                   (site(c, 0, 2), site(cell(i - 1, j), 1, 2), 2, "o"),
                                   (site(c, 0, 3), site(c, 1, 3), 3, "o")]
        else:
            self.N = 2 * M
            for j in range(L2):
                for i in range(L1):
                    c = cell(i, j)
                    self.bonds += [(2 * c, 2 * cell(i, j - 1) + 1, 1, "h"), (2 * c, 2 * cell(i - 1, j) + 1, 2, "h"),
                                   (2 * c, 2 * c + 1, 3, "h")]
        self.cell = cell
        nb = [[] for _ in range(self.N)]
        for n, (j, k, a, _) in enumerate(self.bonds):
            nb[j].append((k, a, n, 1))
            nb[k].append((j, a, n, -1))
        self.nb = nb
        self.paths = []                                                                       # (j, k, l, a, b, c)
        if kind == "honey":
            for k in range(self.N):
                for (j, a, _, _) in nb[k]:
                    for (l, c, _, _) in nb[k]:
                        if a < c:
                            self.paths.append((j, k, l, a, 6 - a - c, c))

    def coupling(self, kind, J, Jo):
        return Jo if kind == "o" else J

    def matrix(self, u, J=1.0, Jo=1.0, kappa=0.0):
        A = np.zeros((self.N, self.N))
        U = {}
        for n, (j, k, a, kd) in enumerate(self.bonds):
            U[j, k], U[k, j] = u[n], -u[n]
            v = -2 * self.coupling(kd, J, Jo) * u[n]
            A[j, k] += v
            A[k, j] -= v
        if kappa:
            for (j, k, l, a, b, c) in self.paths:
                v = 2 * kappa * EPS[a, c, b] * U[j, k] * U[k, l]
                A[j, l] += v
                A[l, j] -= v
        return A

    def gauge_classes(self):
        """One gauge field for every gauge class: u = 1 on a spanning tree, free signs on the other bonds."""
        seen, tree, stack = {0}, set(), [0]
        while stack:
            j = stack.pop()
            for (k, _, n, _) in self.nb[j]:
                if k not in seen:
                    seen.add(k)
                    tree.add(n)
                    stack.append(k)
        free = [n for n in range(len(self.bonds)) if n not in tree]
        for bits in range(1 << len(free)):
            u = [1] * len(self.bonds)
            for i, n in enumerate(free):
                if bits >> i & 1:
                    u[n] = -1
            yield u

    def star_field(self, chi=1, flip_rows=(0, 0), flipped_edges=(), Jo_sign=1):
        """Uniform chirality chi, outer signs s_b = 1 except on two lines (holonomies) and on the listed outer bonds."""
        u = []
        for n, (j, k, a, kd) in enumerate(self.bonds):
            if kd == "t":
                u.append(-chi)                                                                # A = +2 chi counterclockwise
            else:
                s = 1
                i0, j0 = (j // 6) % self.L1, (j // 6) // self.L1
                if a == 1 and j0 == 0 and flip_rows[1]:
                    s = -s
                if a == 2 and i0 == 0 and flip_rows[0]:
                    s = -s
                if n in flipped_edges:
                    s = -s
                u.append(-Jo_sign * s)
        return u

    def honey_field(self, J, flip_rows=(0, 0)):
        u = []
        for n, (j, k, a, kd) in enumerate(self.bonds):
            i0, j0 = (j // 2) % self.L1, (j // 2) // self.L1
            s = -1 if (a == 1 and j0 == 0 and flip_rows[1]) else 1
            if a == 2 and i0 == 0 and flip_rows[0]:
                s = -s
            u.append(-J * s)
        return u


def perm_sign(p):
    p, s = list(p), 1
    for i in range(len(p)):
        while p[i] != i:
            j = p[i]
            p[i], p[j] = p[j], p[i]
            s = -s
    return s


def pf_sign(A):
    """Sign of the Pfaffian of a real antisymmetric matrix (0 if it vanishes numerically)."""
    A, n, s = A.copy(), len(A), 1
    for i in range(0, n - 1, 2):
        j = i + 1 + int(np.argmax(abs(A[i, i + 1:])))
        if abs(A[i, j]) < 1e-9:
            return 0
        if j != i + 1:
            A[[i + 1, j]] = A[[j, i + 1]]
            A[:, [i + 1, j]] = A[:, [j, i + 1]]
            s = -s
        a = A[i, i + 1]
        s *= int(np.sign(a))
        r, q = A[i, i + 2:].copy(), A[i + 1, i + 2:].copy()
        A[i + 2:, i + 2:] += (np.outer(q, r) - np.outer(r, q)) / a
    return s


def gauge_product(lat, u, A, flavours):
    """Value of prod_j D_j in the vacuum of A, computed by reordering all Majorana operators.

    one flavour:    D_j = b1 b2 b3 c;      three flavours:  D_j = -i c1 c2 c3 b1 b2 b3.
    The vacuum value of c_1 ... c_N is i^(-N/2) (-1)^(N/2) sgn Pf A for each flavour."""
    N = lat.N
    word = []
    for j in range(N):
        b = [("b", j, a) for a in (1, 2, 3)]
        word += b + [("c", j, 1)] if flavours == 1 else [("c", j, f) for f in (1, 2, 3)] + b
    target = []
    for (j, k, a, _) in lat.bonds:
        target += [("b", j, a), ("b", k, a)]
    for f in range(1, flavours + 1):
        target += [("c", j, f) for j in range(N)]
    pos = {w: i for i, w in enumerate(target)}
    z = perm_sign([pos[w] for w in word]) * (1 if flavours == 1 else (-1j) ** N)
    for n in range(len(lat.bonds)):
        z *= -1j * u[n]                                                                       # b_j b_k = -i u_jk
    pf = pf_sign(A)
    z *= ((1j) ** (-(N // 2)) * (-1) ** (N // 2) * pf) ** flavours
    assert abs(z.imag) < 1e-9 and abs(abs(z.real) - abs(pf)) < 1e-9
    return int(round(z.real))


def spin_matrix(lat, J, Jo, kappa, mu):
    """Matrix of H + mu S^z.  Qubit 2j is the spin of site j, qubit 2j+1 its orbital."""
    nq = 2 * lat.N
    dim = 1 << nq
    s = np.arange(dim)
    H = np.zeros((dim, dim), complex if kappa else float)

    def add(coef, ops):
        flip, z, phase = 0, 0, coef
        for q, a in ops:
            if a in (1, 2):
                flip ^= 1 << q
            if a in (2, 3):
                z ^= 1 << q
            if a == 2:
                phase = phase * 1j
        par = s & z
        for sh in (16, 8, 4, 2, 1):
            par = par ^ (par >> sh)
        v = phase * (1 - 2.0 * (par & 1))
        H[s ^ flip, s] += v if kappa else np.real(v)

    for (j, k, a, kd) in lat.bonds:
        for d in (1, 2, 3):
            add(lat.coupling(kd, J, Jo), [(2 * j, d), (2 * k, d), (2 * j + 1, a), (2 * k + 1, a)])
    if kappa:
        for (j, k, l, a, b, c) in lat.paths:
            for d in (1, 2, 3):
                add(kappa, [(2 * j, d), (2 * l, d), (2 * j + 1, a), (2 * k + 1, b), (2 * l + 1, c)])
    for j in range(lat.N):
        add(mu / 2, [(2 * j, 3)])
    return H
