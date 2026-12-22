"""Check 2: three spins 1/2 as one site.

Part A  the operators T^1, T^2, T^3 and t^1, t^2, t^3 on three spins 1/2.
Part B  a bond term (six spins) and a path term (nine spins): they are the spin-orbital terms if all trimers have
        total spin 1/2, and zero if one has total spin 3/2.  Since the Hamiltonian is a sum of such terms, this
        gives the block form used for Theorem 1.3.  With t^a in place of T^a the second statement must fail.
Part C  min H(G - M) >= E_0 for every set M of removed sites on the smallest clusters (inequality (5.2)).
"""
import itertools
import os
import sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from models import Lattice, spin_matrix

ok = True


def verdict(text, good):
    global ok
    ok &= bool(good)
    print(("  ok      " if good else "  FAILED  ") + text, flush=True)


P = [np.eye(2, dtype=complex), np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1.0 + 0j, -1])]
zero = lambda X: float(np.max(abs(X))) < 1e-12


def kron(*m):
    out = np.eye(1, dtype=complex)
    for x in m:
        out = np.kron(out, x)
    return out


s = [[kron(*[P[a] / 2 if i == q else P[0] for i in range(3)]) for a in (1, 2, 3)] for q in range(3)]
dot = lambda A, B: sum(x @ y for x, y in zip(A, B))
cross = lambda A, B: [A[1] @ B[2] - A[2] @ B[1], A[2] @ B[0] - A[0] @ B[2], A[0] @ B[1] - A[1] @ B[0]]
S = [s[0][a] + s[1][a] + s[2][a] for a in range(3)]
s12, s23, s31 = dot(s[0], s[1]), dot(s[1], s[2]), dot(s[2], s[0])
T = [4 / 3 * s12 - 2 / 3 * (s23 + s31), 2 / 3 ** .5 * (s31 - s23), 4 / 3 ** .5 * dot(s[0], cross(s[1], s[2]))]
t = [2 * s12 + np.eye(8) / 2, T[1], T[2]]
S2 = dot(S, S)
q12 = (15 / 4 * np.eye(8) - S2) / 3                                      # projection on total spin 1/2
q32 = np.eye(8) - q12


def part_a():
    print("A  operators of one trimer")
    verdict("T^a T^b = delta_ab + i eps_abc T^c on spin 1/2, T^a = 0 on spin 3/2",
            zero(T[0] @ T[1] - 1j * T[2]) and all(zero(x @ x - q12) for x in T) and all(zero(x @ q32) for x in T)
            and zero(T[1] @ T[2] - 1j * T[0]) and zero(T[2] @ T[0] - 1j * T[1]))
    verdict("T^a commutes with S; T^a = q t^a q; (2 S^a)^2 = 1 on spin 1/2",
            all(zero(x @ y - y @ x) for x in T for y in S) and all(zero(q12 @ y @ q12 - x) for x, y in zip(T, t))
            and all(zero(q12 @ (4 * x @ x) - q12) for x in S))
    verdict("t^1 = 1 and t^2 = t^3 = 0 on spin 3/2; S^2 - 3/4 = 3 there",
            zero(t[0] @ q32 - q32) and zero(t[1] @ q32) and zero(t[2] @ q32) and zero(S2 @ q32 - 15 / 4 * q32))
    Y = kron(P[2], P[2], P[2])
    rev = [Y @ x.conj() @ Y.conj().T for x in T]
    verdict("time reversal: T^1, T^2 even, T^3 odd", zero(rev[0] - T[0]) and zero(rev[1] - T[1]) and zero(rev[2] + T[2]))
    n = lambda qa, qb: float(np.max(abs(np.linalg.eigvalsh(np.kron(qa, qb) @ sum(np.kron(x, x) for x in S) @ np.kron(qa, qb)))))
    verdict("norm of S_i.S_j: 3/4, 5/4, 15/4 for spins (1/2,1/2), (3/2,1/2), (3/2,3/2)",
            np.allclose([n(q12, q12), n(q32, q12), n(q32, q32)], [.75, 1.25, 3.75]))


def iso():
    """Isometry from (spin) x (orbital) = C2 x C2 to three spins 1/2 with S -> sigma/2 and T -> tau."""
    w, v = np.linalg.eigh(q12 @ (S[2] + 0.1 * T[2]) @ q12 + 10 * q32)
    order = np.argsort(-w[:4])                                           # (up, T3=1), (up, -1), (down, 1), (down, -1)
    W = v[:, order]
    down = lambda x: (S[0] - 1j * S[1]) @ x
    W[:, 2] = down(W[:, 0])
    W[:, 1] = T[0] @ W[:, 0]
    W[:, 3] = down(W[:, 1])
    return W


def part_b():
    print("B  bond and path terms of true spins 1/2")
    W = iso()
    sig = [kron(P[a], P[0]) for a in (1, 2, 3)]
    tau = [kron(P[0], P[a]) for a in (1, 2, 3)]
    verdict("isometry: S W = W sigma/2, T W = W tau",
            zero(W.conj().T @ W - np.eye(4)) and all(zero(S[a] @ W - W @ sig[a] / 2) and zero(T[a] @ W - W @ tau[a]) for a in range(3)))

    def bond(X, a):
        return 4 * sum(np.kron(X[a] @ S[d], X[a] @ S[d]) for d in range(3))

    def path(X, a, b, c):
        return 4 * sum(kron(X[a] @ S[d], X[b], X[c] @ S[d]) for d in range(3))

    good, wrong = True, 0.0
    for a in range(3):
        so = sum(np.kron(tau[a] @ sig[d], tau[a] @ sig[d]) for d in range(3))
        WW = np.kron(W, W)
        good &= zero(bond(T, a) @ WW - WW @ so) and zero(bond(T, a) @ np.kron(q32, np.eye(8)))
        wrong = max(wrong, float(np.max(abs(bond(t, a) @ np.kron(q32, np.eye(8))))))
    verdict("bond terms, three colours", good)
    good = True
    WWW = kron(W, W, W)
    for a, b, c in itertools.permutations(range(3)):
        so = sum(kron(tau[a] @ sig[d], tau[b], tau[c] @ sig[d]) for d in range(3))
        X = path(T, a, b, c)
        good &= zero(X @ WWW - WWW @ so) and all(zero(X @ kron(*[q32 if i == m else np.eye(8) for i in range(3)])) for m in range(3))
    verdict("path terms, six colour orders", good)
    verdict("control: with t^1 in place of T^1 a bond term does not vanish on a trimer of spin 3/2 (entry %.2f)" % wrong, wrong > .1)


class Part:
    """The lattice with the sites of M removed: only terms whose sites are all kept."""

    def __init__(self, lat, M):
        new = {j: i for i, j in enumerate(j for j in range(lat.N) if j not in M)}
        self.N = len(new)
        self.bonds = [(new[j], new[k], a, kd) for (j, k, a, kd) in lat.bonds if j in new and k in new]
        self.paths = [(new[j], new[k], new[l], a, b, c) for (j, k, l, a, b, c) in lat.paths if j in new and k in new and l in new]
        self.coupling = lat.coupling


def part_c():
    print("C  lowest energy of H(G-M), all sets M of removed sites, in the space of the spins and orbitals")
    for name, lat, J, Jo, kappa in [("star 1x1, x=1", Lattice("star", 1, 1), 1, 1.0, 0), ("honeycomb 3 cells, kappa=0.23", Lattice("honey", 3, 1, 1), 1, 0, .23)]:
        E = [min(float(np.linalg.eigvalsh(spin_matrix(Part(lat, set(M)), J, Jo, kappa, 0.0))[0]) if m < lat.N else 0.0
                 for M in itertools.combinations(range(lat.N), m)) for m in range(lat.N + 1)]
        verdict("%s: E_0 = %.6f; min H(G-M) - E_0 for |M| = 1..6: %s" % (name, E[0], " ".join("%.2f" % (x - E[0]) for x in E[1:])),
                min(E[1:]) >= E[0] - 1e-9)


part_a()
part_b()
part_c()
print("RESULT check_trimer", "OK" if ok else "FAILED")
sys.exit(0 if ok else 1)
