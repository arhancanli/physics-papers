"""Finite check, not part of the proof.  usage: python3 -I torus.py
Exact diagonalisation (floating point) of H(r) - E_D on two small tori in the sector S_z = 0:
  4 x 4, where the theorem applies: lowest energy orthogonal to the dimer state D, against the bound 1 - r/r*;
  2 x 4, where a side is too short for the theorem: there D stops being the ground state below r*.
Pairs that meet twice around a short side are counted twice."""
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh

RSTAR = 0.6335


def partner(x, y):
    return {(0, 0): (x + 1, y + 1), (1, 1): (x - 1, y - 1), (1, 0): (x + 1, y - 1), (0, 1): (x - 1, y + 1)}[(x % 2, y % 2)]


def torus(a, b):
    n = a * b
    site = lambda x, y: (x % a) * b + y % b
    st = np.array([q for q in range(1 << n) if bin(q).count("1") == n // 2], dtype=np.int64)
    pos = np.full(1 << n, -1)
    pos[st] = np.arange(len(st))

    def heisenberg(i, j):  # S_i.S_j = swap/2 - 1/4
        x = ((st >> i) ^ (st >> j)) & 1
        t = pos[st ^ ((x << i) | (x << j))]
        return sp.csr_matrix((np.full(len(st), 0.5), (np.arange(len(st)), t))) - 0.25 * sp.identity(len(st))

    dimers = sorted({tuple(sorted((site(x, y), site(*partner(x, y))))) for x in range(a) for y in range(b)})
    edges = [(site(x, y), site(*q)) for x in range(a) for y in range(b) for q in ((x + 1, y), (x, y + 1))]
    assert len(dimers) == n // 2 and len(edges) == 2 * n
    hd = sum(heisenberg(*e) for e in dimers) + 0.75 * len(dimers) * sp.identity(len(st))
    he = sum(heisenberg(*e) for e in edges)
    d = np.ones(len(st))
    for i, j in dimers:
        d *= 1.0 * ((st >> i) & 1) - ((st >> j) & 1)
    d /= np.linalg.norm(d)
    return hd.tocsr(), he.tocsr(), d


def lowest(hd, he, d, r):
    h = hd + r * he
    assert np.linalg.norm(h @ d) < 1e-10  # D is an eigenvector with energy E_D
    v0 = np.random.default_rng(1).normal(size=len(d))
    if len(d) < 200:
        return float(np.linalg.eigvalsh(h.toarray() + 50 * np.outer(d, d))[0])
    op = sp.linalg.LinearOperator(h.shape, matvec=lambda v: h @ v + 50 * d * (d @ v), dtype=float)
    return float(eigsh(op, k=1, which="SA", v0=v0, tol=1e-9)[0][0])


for sides, ratios in (((4, 4), (0.0, 0.3, 0.5, 0.6, 0.6335, 0.66, 0.67)), ((2, 4), (0.49, 0.51, 0.6335))):
    data = torus(*sides)
    print(f"torus {sides[0]} x {sides[1]}, dimension {len(data[2])}")
    for r in ratios:
        e, bound = lowest(*data, r), 1 - r / RSTAR
        note = "theorem does not apply" if min(sides) < 4 or r > RSTAR else ("bound holds" if e >= bound - 1e-9 else "BOUND VIOLATED")
        print(f"  r = {r:<6}  lowest energy orthogonal to D, above E_D: {e:+.4f}   1 - r/r* = {bound:+.4f}   {note}")
        if note == "BOUND VIOLATED":
            raise SystemExit(1)
print("TORUS OK")
