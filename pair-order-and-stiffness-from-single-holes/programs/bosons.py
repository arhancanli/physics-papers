#!/usr/bin/env python3
"""Hard-core bosons (the holes) on small tori: tests of the finite statements of the paper in floating point.
No part of any proof; 9 or 16 vertices say nothing about large systems.  Controls that must fail are marked CONTROL."""
import itertools, resource, sys
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh
rng = np.random.default_rng(20270101); bad = []
def check(name, ok, info=""):
    print(("ok    " if ok else "WRONG ") + name, info, flush=True)
    if not ok: bad.append(name)

def torus(L, m=1):
    """edges (v, w, direction, crosses the plane); sites (v,i) = m*v+i"""
    E = []
    for x in range(L):
        for y in range(L):
            v = x * L + y
            E += [(v, ((x + 1) % L) * L + y, 0, x == L - 1), (v, x * L + (y + 1) % L, 1, y == L - 1)]
    return E
class Bosons:
    def __init__(s, V, E, m, N):
        s.V, s.E, s.m, s.N = V, E, m, N
        s.S = np.array([sum(1 << i for i in c) for c in itertools.combinations(range(m * V), N)], dtype=np.int64); s.S.sort()
        s.hop = []                                   # one sparse matrix per edge: hole from v to w
        n = len(s.S); I = np.arange(n)
        for v, w, *_ in E:
            r, c = [], []
            for i in range(m):
                for j in range(m):
                    a, b = m * v + i, m * w + j
                    k = I[(s.S >> a & 1 == 1) & (s.S >> b & 1 == 0)]
                    r.append(np.searchsorted(s.S, s.S[k] ^ (1 << a) ^ (1 << b))); c.append(k)
            r, c = np.concatenate(r), np.concatenate(c); s.hop.append(sp.csr_matrix((np.ones(len(r)), (r, c)), shape=(n, n)))
    def ground(s, u=None, phi=(0, 0), keep=None, vec=False):
        M = sp.csr_matrix((len(s.S),) * 2, dtype=complex)
        for l, (v, w, d, cr) in enumerate(s.E):
            if keep is not None and not keep[l]: continue
            z = (1 if u is None else u[l]) * np.exp(1j * phi[d] * cr); M = M - z * s.hop[l] - np.conj(z) * s.hop[l].T
        if not np.any(np.iscomplex(M.data)): M = M.real
        if M.shape[0] < 300: e, U = np.linalg.eigh(M.toarray())
        else: e, U = eigsh(M, k=1, which='SA', tol=1e-11)
        k = np.argmin(e); return (e[k], np.abs(U[:, k])) if vec else e[k]

def doubling():
    print("1. Lemma (doubling): E(u,phi) - E(0) >= (E(2 phi) - E(0))/4 for Z2 fields u, 3 x 3")
    E = torus(3); w1, strong, sub = 9., 0, 9.
    for N in (1, 2, 3, 4):
        b = Bosons(9, E, 1, N); e0 = b.ground()
        for _ in range(40):
            u = rng.choice((1, -1), 18); phi = rng.uniform(-np.pi, np.pi, 2); e = b.ground(u, phi); d = b.ground(None, 2 * phi)
            w1 = min(w1, e - e0 - (d - e0) / 4); strong += e < b.ground(None, phi) - 1e-9
            keep = rng.random(18) < .6; gone = rng.integers(0, 9, 2)          # formula (outside): edges and vertices removed
            keep &= np.array([v not in gone and w not in gone for v, w, *_ in E])
            M = [k for k, c in enumerate(b.S) if not any(c >> int(g) & 1 for g in gone)]
            if M: sub = min(sub, lowsub(b, M, u, phi, keep) - e0 - (d - e0) / 4)
    check("160 random cases, smallest margin", w1 > -1e-9, f"{w1:.4f}")
    check("the same with two vertices and 40 per cent of the edges removed", sub > -1e-9, f"{sub:.4f}")
    check("CONTROL the stronger E(u,phi) >= E(0,phi) is false", strong > 0, f"{strong} of 160")
def lowsub(b, M, u, phi, keep):
    A = sp.csr_matrix((len(b.S),) * 2, dtype=complex)
    for l, (v, w, d, cr) in enumerate(b.E):
        if keep[l]: z = u[l] * np.exp(1j * phi[d] * cr); A = A - z * b.hop[l] - np.conj(z) * b.hop[l].T
    return np.linalg.eigvalsh(A.toarray()[np.ix_(M, M)])[0]

def exchange():
    print("2. Lemma (exchange): p = Psi^2, T = exchange of the contents of two neighbouring sites")
    for L, m, N in ((3, 1, 3), (3, 2, 4), (4, 1, 4), (4, 1, 8)):
        b = Bosons(L * L, torus(L), m, N); _, psi = b.ground(vec=True); p = psi ** 2; p /= p.sum()
        x, y = 0, m * b.E[0][1]; mob = (b.S >> x & 1) != (b.S >> y & 1)
        T = np.where(mob, np.searchsorted(b.S, np.where(mob, b.S ^ (1 << x) ^ (1 << y), b.S)), np.arange(len(p)))
        J = lambda q: .5 * np.sqrt(q * q[T])[mob].sum()
        c = 4 * m - 1; lam = np.array([.001, .01, .05, .1, .25, .5])
        gain = max((J((1 - l) * p + l * p[T]) - J(p)) / l for l in lam)
        o = np.argsort(-p[T] / p); a, t = np.cumsum(p[o]), np.cumsum(p[T][o])        # worst sets A: largest p(TA)/p(A)
        r = (t / (5 * np.sqrt(2 * m) * a ** .25)).max()
        check(f"L={L} m={m} N={N}: gain/lambda <= {c}", gain <= c, f"{gain:.3f}; max p(TA)/bound {r:.3f}; max p(TA)/p(A) {(p[T] / p).max():.2f}")
    q = np.full(len(p), 1e-9); q[np.argmax(mob)] = 1; q /= q.sum(); g = (J(.999 * q + .001 * q[T]) - J(q)) / .001
    check("CONTROL a state that is no ground state violates the gain bound", g > c, f"{g:.1f} > {c}")

def pairs():
    print("3. Pair correlation <D_l* D_l'> of the holes, 4 x 4, smallest value over all disjoint edges; second differences")
    E = torus(4); en = {}
    for N in range(0, 17):
        b = Bosons(16, E, 1, N); e, psi = b.ground(vec=True); en[N] = e
        if N in (2, 4, 6, 8, 10, 12):
            psi = psi / np.linalg.norm(psi); lo = []
            bits = [(1 << v) | (1 << w) for v, w, *_ in E]; l = bits[0]
            for k in range(1, len(E)):
                if bits[k] & l: continue
                i = np.flatnonzero((b.S & l == l) & (b.S & bits[k] == 0)); lo.append(psi[i] @ psi[np.searchsorted(b.S, b.S[i] ^ l ^ bits[k])])
            d = N / 16; print(f"      delta={d:.3f}: min {min(lo):.4f}, max {max(lo):.4f}, delta^2(1-delta)^2 = {d * d * (1 - d) ** 2:.4f}")
            if not min(lo) > 0: bad.append("pair correlation")
    s = [16 * (en[N + 1] + en[N - 1] - 2 * en[N]) for N in range(1, 16)]
    check("second differences times V, N = 1..15, all > 0", min(s) > 0, f"{min(s):.2f} to {max(s):.2f}")
    check("lowest slopes -2dm, +2dm at the ends", abs(en[1] - en[0] + 4) < 1e-9 and abs(en[16] - en[15] - 4) < 1e-9)

def twist():
    print("4. Twist (phi,0) on 4 x 4: bosons without field, and the minimum over the four flat Z2 fields")
    E = torus(4); ok = True
    for N in (2, 4, 8):
        b = Bosons(16, E, 1, N); e0 = b.ground(); f = np.linspace(0, 2 * np.pi, 9); one = np.array([b.ground(None, (x, 0)) for x in f]) - e0
        mi = np.array([min(b.ground(None, (x + np.pi * i, np.pi * j)) for i in (0, 1) for j in (0, 1)) for x in f]) - e0
        dist = np.abs((f + np.pi / 2) % np.pi - np.pi / 2); d = N / 16; c = d * d * (1 - d) ** 2 / 1250
        print(f"      N={N}: bosons", " ".join(f"{x:.3f}" for x in one), "| electrons", " ".join(f"{x:.3f}" for x in mi))
        ok &= abs(mi[:5] - mi[4:]).max() < 1e-8 and one[4] > .5 and (mi >= c * dist ** 2 - 1e-9).all() and (mi <= dist ** 2 * d + 1e-9).all()
    check("electrons: period pi, between the two bounds; CONTROL bosons without the Z2 field: period 2 pi only", ok)

doubling(); exchange(); pairs(); twist()
print(f"peak {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6:.0f} MB")
print("RESULT bosons.py:", "all tests as expected" if not bad else f"{len(bad)} UNEXPECTED: {bad}")
sys.exit(bool(bad))
