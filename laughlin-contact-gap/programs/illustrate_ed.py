"""Exact diagonalisation, floating point (illustration, not part of the proof): lowest positive energy of the Hamiltonian.

Usage: python3 -I illustrate_ed.py large | small | plane
large: tori with shortest period >= 9 sqrt2 magnetic lengths; small: square tori at filling 1/2; plane: all degrees up to a limit.
"""
import itertools
import math
import os
import sys
from array import array
import numpy as np
import scipy.sparse as sp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_torus import Torus


def build(t, N, K):
    n0, w = t.n0, t.pair_weights()
    source = [c for c in itertools.combinations_with_replacement(range(n0), N) if sum(c) % n0 == K]
    target = {c: i for i, c in enumerate(itertools.combinations_with_replacement(range(n0), N - 2))}
    data = [(array('i'), array('i'), array('d'), array('d')) for _ in range(2)]
    for i, x in enumerate(source):
        seen = set()
        for p in range(N):
            for q in range(p + 1, N):
                a, b = x[p], x[q]
                if (a, b) in seen:
                    continue
                seen.add((a, b))
                row = target[x[:p] + x[p + 1:q] + x[q + 1:]]
                f = math.sqrt(x.count(a) * (x.count(a) - 1)) if a == b else 2 * math.sqrt(x.count(a) * x.count(b))
                for h in (0, 1):
                    z = f * w[(a + b) % n0 + h * n0, b]
                    if abs(z) > 1e-15:
                        for A, v in zip(data[h], (row, i, z.real, z.imag)):
                            A.append(v)
    out = []
    for r, c, re, im in data:
        if len(r):
            out.append(sp.csr_matrix((np.frombuffer(re) + 1j * np.frombuffer(im),
                                      (np.frombuffer(r, np.int32), np.frombuffer(c, np.int32))), shape=(len(target), len(source))))
    return out, len(source)


def lowest(t, N, K):
    """lowest positive eigenvalue; above dimension 1200 by the Lanczos method"""
    M, d = build(t, N, K)
    if d <= 1200:
        e = np.linalg.eigvalsh(sum((m.conj().T @ m).toarray() for m in M))
        return min(x for x in e if x > 1e-9)
    apply = lambda v: sum(m.conj().T @ (m @ v) for m in M)
    rng = np.random.default_rng(5)
    v = apply(apply(rng.normal(size=d) + 1j * rng.normal(size=d)))
    v /= np.linalg.norm(v)
    u, beta, al, be = 0 * v, 0., [], []
    for _ in range(900):
        w = apply(v) - beta * u
        a = np.vdot(v, w).real
        w -= a * v
        beta = np.linalg.norm(w)
        al.append(a)
        be.append(beta)
        u, v = v, w / beta
    e, X = np.linalg.eigh(np.diag(al) + np.diag(be[:-1], 1) + np.diag(be[:-1], -1))
    return next(x for x, y in zip(e, abs(X[-1] * be[-1])) if x > 1e-6 and y < 2e-3 and x > 5 * y)


if __name__ == '__main__':
    part, hexagonal = sys.argv[1], complex(.5, math.sqrt(3) / 2)
    if part == 'plane':
        import check_plane as P
        for N, top in ((3, 20), (4, 24), (5, 30)):
            best = min((min(x for x in np.append(np.linalg.eigvalsh(P.H(N, L)), 9) if x > 1e-9), L) for L in range(2, top + 1))
            print(f'plane, N = {N}, total degree <= {top}: lowest positive energy {best[0]:.4f} (degree {best[1]})', flush=True)
    else:
        jobs = {'large': [(23, hexagonal, 0, 0, (2, 3, 4, 5, 6, 7)), (26, 1j, 0, 0, (4, 5)), (26, 1j, .8, .37, (4, 5)),
                          (25, complex(.4, .95), 0, 0, (4, 5)), (40, 1.543j, 0, 0, (3, 4)), (60, complex(.3, 2.29), .5, .2, (3, 4))],
                'small': [(2 * N, 1j, 0, 0, (N,)) for N in (3, 4, 5, 6, 7, 8)]}[part]
        for flux, tau, twist, shift, Ns in jobs:
            t = Torus(flux, tau, twist, shift, 0)
            for N in Ns:
                g = math.gcd(N, flux)                    # inequivalent momenta: 0 <= K < g; K and -K are equivalent without twist
                e = min(lowest(t, N, K) for K in range(g if g <= 4 else g // 2 + 1))
                print(f'N_phi = {flux}, tau = {tau.real:.2f}+{tau.imag:.2f}i, twist ({twist}, {shift}), shortest period '
                      f'{t.lam * math.sqrt(2):.2f} l, N = {N}: lowest positive energy {e:.4f}', flush=True)
    print('RESULT illustrate_ed', part, 'OK')
