"""Check 3: the spin of a vortex.

Part A  d triplets of zero modes: spin content of the irreducible representation (d = 1, 2, 3, 4).
Part B  star lattice, two vortices far apart: number of low modes, their weight and the spin S^z near one vortex in the
        state in which both zero-mode spins point up; cost of the pair as a function of the distance.
        Control: x = 2.5, where the Chern number is 0; there no low mode is found and the vortex has spin 0.
Part C  honeycomb with kappa = 0.2, the same.
"""
import os
import sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from models import Lattice

ok = True


def verdict(text, good):
    global ok
    ok &= bool(good)
    print(("  ok      " if good else "  FAILED  ") + text, flush=True)


def part_a():
    print("A  zero-mode triplets")
    X, Y, Z, I = np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1.0 + 0j, -1]), np.eye(2)

    def gammas(n):
        q, out = (n + 1) // 2, []
        for i in range(n):
            m = np.eye(1, dtype=complex)
            for r in range(q):
                m = np.kron(m, Z if r < i // 2 else ((X, Y)[i % 2] if r == i // 2 else I))
            out.append(m)
        if n % 2:                                                        # irreducible for an odd number of generators
            half = 2 ** (q - 1)
            prod = np.eye(2 ** q, dtype=complex)
            for g in out:
                prod = prod @ g
            w, v = np.linalg.eig(prod)
            B = np.linalg.qr(v[:, abs(w - w[0]) < 1e-9])[0]
            assert B.shape[1] == half
            out = [B.conj().T @ g @ B for g in out]
        return out

    for d in (1, 2, 3, 4):
        g = gammas(3 * d)
        S = [sum(-0.5j * g[3 * m + a] @ g[3 * m + b] for m in range(d)) for a, b in ((1, 2), (2, 0), (0, 1))]
        lie = max(np.max(abs(S[0] @ S[1] - S[1] @ S[0] - 1j * S[2])), np.max(abs(S[0] @ g[1] - g[1] @ S[0] - 1j * g[2])))
        c = np.linalg.eigvalsh(sum(x @ x for x in S))
        spins = abs(np.round((np.sqrt(abs(1 + 4 * c)) - 1) / 2, 6))
        content = {float(v): int(round(np.sum(spins == v) / (2 * v + 1))) for v in np.unique(spins)}
        half_odd = all(abs(v % 1 - .5) < 1e-6 for v in content)
        verdict("d = %d%s: dimension %d, spins (multiplicity) %s" % (d, "" if d % 2 else " (control)", len(c), content),
                lie < 1e-12 and half_odd == (d % 2 == 1))


def edges(lat, p, q):
    """Outer bonds that cross the unit edges of a lattice path from p to q along a_1 and then a_2."""
    out, (i, j) = [], p
    while i != q[0]:
        out.append(next(n for n, b in enumerate(lat.bonds) if b[2] == 1 and b[3] in "oh" and b[0] // (lat.N // lat.cells) == lat.cell(i, j)))
        i += 1
    while j != q[1]:
        out.append(next(n for n, b in enumerate(lat.bonds) if b[2] == 2 and b[3] in "oh" and b[0] // (lat.N // lat.cells) == lat.cell(i, j)))
        j += 1
    return out


def fluxes(lat, u):
    """Signs v_p (up to a common sign) from the product of outer signs around each point of the triangular lattice."""
    v = np.ones(lat.cells, int)
    for n, (j, k, a, kd) in enumerate(lat.bonds):
        if kd in "oh":
            i, r = (j // (lat.N // lat.cells)) % lat.L1, (j // (lat.N // lat.cells)) // lat.L1
            ends = {1: [(i, r), (i + 1, r)], 2: [(i, r), (i, r + 1)], 3: [(i + 1, r), (i, r + 1)]}[a]
            for e in ends:
                v[lat.cell(*e)] *= -u[n]
    return v


def position(lat):
    a1, a2 = np.array([1.0, 0]), np.array([.5, 3 ** .5 / 2])
    pos = []
    for c in range(lat.cells):
        o = (c % lat.L1) * a1 + (c // lat.L1) * a2
        if lat.kind == "star":
            mid = {1: a1 / 2, 2: a2 / 2, 3: (a1 + a2) / 2}
            low = {1: a1 / 2 + a2, 2: a2 / 2 + a1, 3: (a1 + a2) / 2}
            up_c, dn_c = (a1 + a2) / 3, 2 * (a1 + a2) / 3
            pos += [o + mid[k] * .9 + up_c * .1 for k in (1, 2, 3)] + [o + low[k] * .9 + dn_c * .1 for k in (1, 2, 3)]
        else:
            pos += [o + (a1 + a2) / 3, o + 2 * (a1 + a2) / 3]
    return np.array(pos)


def torus_distance(lat, pos, c):
    a1, a2 = np.array([1.0, 0]), np.array([.5, 3 ** .5 / 2])
    ctr = c[0] * a1 + c[1] * a2
    return np.min([np.linalg.norm(pos - ctr + m * lat.L1 * a1 + n * lat.L2 * a2, axis=1) for m in (-2, -1, 0, 1, 2) for n in (-2, -1, 0, 1, 2)], axis=0)


def pair(lat, field, args, p, q):
    base = field()
    u = list(base)
    for n in edges(lat, p, q):
        u[n] = -u[n]
    v = fluxes(lat, u) * fluxes(lat, base)
    assert sorted(np.flatnonzero(v < 0)) == sorted({lat.cell(*p), lat.cell(*q)})
    e0 = np.linalg.eigvalsh(1j * lat.matrix(base, *args))
    e, w = np.linalg.eigh(1j * lat.matrix(u, *args))
    return -.75 * (np.sum(abs(e)) - np.sum(abs(e0))), e, w


def report(name, lat, field, args, dists, low_expected, radius, tol):
    pos = position(lat)
    costs = []
    for r in dists:
        cost, e, w = pair(lat, field, args, (0, 0), (r, 0))
        costs.append(cost)
    pos_e = np.sort(abs(e))[::2]
    near = torus_distance(lat, pos, (0, 0)) < radius
    low = abs(e) < 0.1
    rho = np.sum(abs(w[:, (e < 0) | low]) ** 2, axis=1)                  # flavours 1, 2 form one complex fermion of S^z = 1
    sz = float(np.sum((rho - .5)[near])) if low.any() else 0.0
    print("  %s: cost of the pair at distance %s: %s" % (name, dists, " ".join("%.3f" % c for c in costs)))
    verdict("%s: lowest modes %.1e, %.2f; low modes per flavour %d; S^z within distance %.1f of one vortex %.4f" % (name, pos_e[0], pos_e[1], low.sum(), radius, sz),
            low.sum() == low_expected and abs(sz - (.5 if low_expected else 0)) < tol)


def part_bc():
    print("B  star lattice")
    for L, d, rad, tol in ((4, [1, 2], 1.0, 1e-3), (12, [1, 2, 3, 4, 5, 6], 1.0, 1e-3)):
        lat = Lattice("star", L, L)
        report("L=%d, x=1.0" % L, lat, lambda: lat.star_field(1), (1.0, 1.0), d, 2, rad, tol)
    report("L=12, x=0.5", lat, lambda: lat.star_field(1), (1.0, 0.5), d, 2, 2.8, 1e-2)
    report("L=12, x=2.5 (control)", lat, lambda: lat.star_field(1), (1.0, 2.5), d, 0, 2.8, 1e-9)
    print("C  honeycomb lattice")
    lat = Lattice("honey", 16, 16)
    report("L=16, kappa=0.2", lat, lambda: lat.honey_field(1), (1.0, 0, 0.2), [1, 2, 4, 6, 8], 2, 3.0, 1e-2)


part_a()
part_bc()
print("RESULT check_vortex", "OK" if ok else "FAILED")
sys.exit(0 if ok else 1)
