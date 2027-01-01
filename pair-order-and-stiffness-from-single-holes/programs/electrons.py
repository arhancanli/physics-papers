#!/usr/bin/env python3
"""True fermion operators on small graphs, written from the definitions in Section 2 of the paper.
Floating point; no part of any proof.  A: triangle, whole Fock space sectors.  B: complete graph K4,
all states reached from the product states (48 dimensions).  C: the second Hamiltonian (bare pairs).
Controls that must fail are marked CONTROL."""
import itertools, resource, sys
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh
rt2 = 2 ** -.5
bad = []
def check(name, ok, info=""):
    print(("ok    " if ok else "WRONG ") + name, info, flush=True)
    if not ok: bad.append(name)

class Graph:
    """vertices 0..V-1, edges (v,w); orbitals: site orbital v, edge orbitals V+2l (at v) and V+2l+1 (at w)"""
    def __init__(s, V, edges, faces=()):
        s.V, s.E, s.faces = V, edges, faces
        s.no = V + 2 * len(edges)
        s.end = {}
        s.O = [[v] for v in range(V)]
        for l, (v, w) in enumerate(edges):
            s.end[l, v], s.end[l, w] = V + 2 * l, V + 2 * l + 1
            s.O[v].append(V + 2 * l); s.O[w].append(V + 2 * l + 1)
        s.Omask = [sum(3 << 2 * o for o in O) for O in s.O]
        s.even = [[frozenset(c) for k in range(0, len(O) + 1, 2) for c in itertools.combinations(O, k)] for O in s.O]

def singlet(A):
    """polynomial in creators: product of pair singlets of neighbouring orbitals in the sorted list"""
    A = sorted(A); terms = [(1., ())]
    for i in range(0, len(A), 2):
        a, b = A[i], A[i + 1]
        terms = [(c * f, m + q) for c, m in terms for f, q in ((rt2, (2 * a, 2 * b + 1)), (-rt2, (2 * a + 1, 2 * b)))]
    return terms
SING = {}
def sing(A):
    if A not in SING: SING[A] = singlet(A)
    return SING[A]

def cre(mask, j):
    return None if mask >> j & 1 else (mask | 1 << j, -1 if bin(mask & ((1 << j) - 1)).count('1') & 1 else 1)
def ann(mask, j):
    return None if not mask >> j & 1 else (mask ^ 1 << j, -1 if bin(mask & ((1 << j) - 1)).count('1') & 1 else 1)
def add(d, k, x):
    d[k] = d.get(k, 0) + x
def clean(d): return {k: x for k, x in d.items() if abs(x) > 1e-13}
def lin(*pairs):
    r = {}
    for c, d in pairs:
        for k, x in d.items(): add(r, k, c * x)
    return clean(r)
def dot(a, b): return sum(np.conj(x) * b[k] for k, x in a.items() if k in b)

def create(A, x):
    r = {}
    for mask, a in x.items():
        for c, mon in sing(A):
            m, s = mask, 1
            for j in reversed(mon):
                q = cre(m, j)
                if q is None: break
                m, s = q[0], s * q[1]
            else: add(r, m, a * c * s)
    return clean(r)
def destroy(A, x):
    r = {}
    for mask, a in x.items():
        for c, mon in sing(A):
            m, s = mask, 1
            for j in mon:
                q = ann(m, j)
                if q is None: break
                m, s = q[0], s * q[1]
            else: add(r, m, a * c * s)
    return clean(r)
def Ev(g, v, A1, A, x):
    y = destroy(A, x)
    y = {k: a for k, a in y.items() if not k & g.Omask[v]}
    return create(A1, y) if y else {}
def occupied(g, v, x):
    """the sets A that occur in O_v (singly occupied orbitals) -- only to save time"""
    return {frozenset(o for o in g.O[v] if k >> 2 * o & 3) for k in x}
def P(g, v, x):
    return lin(*[(1, Ev(g, v, A, A, x)) for A in occupied(g, v, x) if len(A) % 2 == 0])
def T(g, l, x, rev=False, dag=False, holes=None):
    """rev False: one electron goes from w to v=E[l][0]; holes=True: the operator D_l (both site electrons are removed)"""
    v, w = g.E[l][::-1] if rev else g.E[l]
    lv, lw = g.end[l, v], g.end[l, w]
    res = []
    for A in occupied(g, v, x):
        if len(A) % 2: continue
        for B in occupied(g, w, x):
            if len(B) % 2 or (lv in A) == (lw in B): continue
            if holes == 'D' and not (v in A and w in B): continue
            if holes == 'D*' and (v in A or w in B): continue
            if holes is None and (v in A or w not in B): continue
            y = Ev(g, w, B ^ {w, lw}, B, x)
            if y: res.append((1, Ev(g, v, A ^ {v, lv}, A, y)))
    return lin(*res)
def nl(g, l, k):
    a, b = g.V + 2 * l, g.V + 2 * l + 1
    return bin(k >> 2 * a & 15).count('1')
def RL(g, ls, x): return {k: a for k, a in x.items() if all(nl(g, l, k) == 1 for l in ls)}
def B(g, p, x):
    y = RL(g, p, x)
    for v in sorted({u for l in p for u in g.E[l]}):
        two = frozenset(g.end[l, v] for l in p if v in g.E[l])
        y = lin(*[(1, Ev(g, v, A ^ two, A, y)) for A in occupied(g, v, y) if len(A) % 2 == 0])
    return RL(g, p, y)
def H(g, x, J, U, K, t, phi=0., cut=0, freeze=0., loop=None):
    r = [(1, {k: (J * g.V + U * sum((nl(g, l, k) - 1) ** 2 for l in range(len(g.E)))) * a for k, a in x.items()})]
    r += [(-J, P(g, v, x)) for v in range(g.V)]
    for p in g.faces:
        b = B(g, p, x); r += [(K / 2, B(g, p, b)), (-K / 2, b)]
    for l in range(len(g.E)):
        ph = np.exp(1j * phi) if l == cut and phi else 1.
        r += [(-t * ph, T(g, l, x)), (-t * np.conj(ph), T(g, l, x, rev=True))]
    if freeze: r.append((-freeze, B(g, loop, x)))
    return lin(*r)
def sector(g, nu, nd):
    f = lambda n, s: [sum(1 << 2 * o + s for o in c) for c in itertools.combinations(range(g.no), n)]
    return [a | b for a in f(nu, 0) for b in f(nd, 1)]
def matrix(g, basis, **kw):
    ix = {k: i for i, k in enumerate(basis)}; r, c, d = [], [], []
    for i, k in enumerate(basis):
        for q, a in H(g, {k: 1.}, **kw).items(): r.append(ix[q]); c.append(i); d.append(a)
    return sp.csr_matrix((d, (r, c)), shape=(len(basis),) * 2)
def low(M, k=4):
    if M.shape[0] < 1400: return np.linalg.eigvalsh(M.toarray())
    return np.sort(eigsh(M, k=k, which='SA', return_eigenvectors=False, tol=1e-10))

def lattice(g, N, u, t=1., stat=1, phi=0., cut=0):
    """N holes on the graph in the Z2 field u; stat=1 hard-core bosons, -1 fermions (Jordan-Wigner order = vertex number)"""
    S = list(itertools.combinations(range(g.V), N)); ix = {s: i for i, s in enumerate(S)}; M = np.zeros((len(S),) * 2, complex)
    for s in S:
        for l, (v, w) in enumerate(g.E):
            for a, b, sg in ((v, w, 1), (w, v, -1)):       # hole a -> b
                if a in s and b not in s:
                    q = tuple(sorted(set(s) - {a} | {b})); sign = 1
                    if stat < 0: sign = (-1) ** (s.index(a) + sorted(set(s) - {a} | {b}).index(b))
                    M[ix[q], ix[s]] += -t * u[l] * sign * np.exp(1j * phi * sg * (l == cut))
    return np.linalg.eigvalsh(M) if len(S) else np.array([0.])
def fields(g):
    """one Z2 field for each gauge class"""
    seen, out = set(), []
    for u in itertools.product((1, -1), repeat=len(g.E)):
        c = min(tuple(u[l] * s[v] * s[w] for l, (v, w) in enumerate(g.E)) for s in itertools.product((1, -1), repeat=g.V))
        if c not in seen: seen.add(c); out.append(u)
    return out

def triangle():
    print("A. triangle, m = 1, no face term; J=5, U=4, t=1, z=2 neighbours: g = min(J-2t, U-2t) = 2")
    g = Graph(3, [(0, 1), (1, 2), (2, 0)]); kw = dict(J=5., U=4., K=0., t=1.); gg = 2.
    F = fields(g)
    Eb = [lattice(g, N, (1, 1, 1))[0] for N in range(4)]
    for Nh, (nu, nd) in ((2, (2, 2)), (0, (3, 3))):
        M = matrix(g, sector(g, nu, nd), **kw); ev = low(M, 8)
        want = np.sort(np.concatenate([lattice(g, Nh, u) for u in F])); cut = Eb[Nh] + gg - 1e-9
        a, b = ev[ev < cut], want[want < cut]
        check(f"levels below E_b+g, {Nh} holes", len(a) == len(b) and np.allclose(a, b, atol=1e-8), f"{len(a)} levels, lowest {ev[0]:.6f}")
    M1 = matrix(g, sector(g, 3, 1), **kw); e1 = low(M1)[0]
    check("spin 1 (Sz=1), 2 holes: gap >= g", e1 >= Eb[2] + gg - 1e-9, f"gap {e1 - Eb[2]:.4f}")
    for Nh, s in ((1, (3, 2)), (3, (2, 1))):
        e = low(matrix(g, sector(g, *s), **kw), 2)[0]
        check(f"odd number of electrons, N_h={Nh}: E >= E_b+g", e >= Eb[Nh] + gg - 1e-9, f"E-E_b = {e - Eb[Nh]:.4f}")
    S = sector(g, 2, 2); spec = lambda f, **q: low(matrix(g, S, **{**kw, **q}, phi=f))
    a, b, c = spec(.7), spec(.7 + np.pi), spec(.7 + np.pi / 2)
    check("period pi of ALL 1296 levels", abs(a - b).max() < 1e-9, f"largest difference {abs(a - b).max():.1e}")
    check("CONTROL shift pi/2 is no period", abs(a - c).max() > .1, f"{abs(a - c).max():.2f}")
    e0, e1, e2 = (spec(f)[0] for f in (0., np.pi / 2, np.pi))
    check("E(pi)=E(0)<E(pi/2)", abs(e0 - e2) < 1e-9 and e1 > e0 + .1, f"{e0:.5f} {e1:.5f} {e2:.5f}")
    fr = [spec(f, freeze=3., loop=(0, 1, 2))[0] for f in (0., np.pi, 2 * np.pi)]
    check("CONTROL edge electrons locked around the ring: period 2 pi, not pi", fr[1] > fr[0] + .1 and abs(fr[2] - fr[0]) < 1e-9, " ".join(f"{x:.5f}" for x in fr))
    neg = [min(lattice(g, 2, u, t=-1.)[0] for u in F if np.prod(u) == s) for s in (1, -1)]
    M = low(matrix(g, S, **{**kw, 't': -1.}))[0]
    check("CONTROL t<0 on an odd face: flux -1 is lowest", neg[1] < neg[0] - .1 and abs(M - neg[1]) < 1e-8, f"flux +1: {neg[0]:.4f}, flux -1: {neg[1]:.4f}, electrons {M:.4f}")

def k4():
    print("B. complete graph K4, m = 1, true fermions, 2 holes, 8 electrons; face term on the triangle 0,1,2")
    E = [(0, 1), (1, 2), (0, 2), (2, 3), (0, 3), (1, 3)]; g = Graph(4, E, [(0, 1, 2)]); kw = dict(J=9., U=8., K=.7, t=1.)
    states = {}
    for holes in itertools.combinations(range(4), 2):
        for sig in itertools.product((0, 1), repeat=6):
            A = [{v} if v not in holes else set() for v in range(4)]
            for l, (v, w) in enumerate(E): u = (v, w)[sig[l]]; A[u].add(g.end[l, u])
            if any(len(a) % 2 for a in A): continue
            x = {0: 1.}
            for v in (2, 0, 3, 1): x = create(frozenset(A[v]), x)        # order of the vertices must not matter
            states[holes, sig] = x
    keys = list(states); n = len(keys); ix = {k: i for i, k in enumerate(keys)}
    y = {0: 1.}; h, s = keys[7]; A = [{v} if v not in h else set() for v in range(4)]
    for l, (v, w) in enumerate(E): u = (v, w)[s[l]]; A[u].add(g.end[l, u])
    for v in range(4): y = create(frozenset(A[v]), y)
    check("number of good states = 6 x 8; order of the product irrelevant", n == 48 and abs(dot(y, states[keys[7]]) - 1) < 1e-12)
    check("total spin 0", all(len(splus(g, states[k])) == 0 for k in keys))
    worst = 0
    for (h, s), x in states.items():
        for l, (v, w) in enumerate(E):
            for rev, a, b in ((False, v, w), (True, w, v)):       # electron b -> a, hole a -> b
                y = T(g, l, x, rev); s2 = tuple(c ^ (i == l) for i, c in enumerate(s))
                if a in h and b not in h:
                    z = states[tuple(sorted(set(h) - {a} | {b})), s2]; worst = max(worst, max(abs(q) for q in lin((1, y), (-1, z)).values()) if lin((1, y), (-1, z)) else 0)
                else: worst = max(worst, len(y))
    check("T_l|sigma,S> = + sum |sigma+l,S'> for all 48 x 12 cases", worst < 1e-12, f"{worst:.1e}")
    M = np.zeros((n, n), complex); leak = 0
    for k, x in states.items():
        y = H(g, x, **kw)
        for q in keys: M[ix[q], ix[k]] = dot(states[q], y)
        leak = max(leak, abs(dot(y, y) - np.linalg.norm(M[:, ix[k]]) ** 2))
    ev = np.linalg.eigvalsh(M); F = fields(g)
    def union(stat): return np.sort(np.concatenate([lattice(g, 2, u, stat=stat) + .7 * (u[0] * u[1] * u[2] < 0) for u in F]))
    check("the 48 levels = bosons in the 8 Z2 fields + K x (flux -1)", leak < 1e-10 and abs(ev - union(1)).max() < 1e-9, f"{abs(ev - union(1)).max():.1e}; lowest {ev[0]:.6f}")
    check("CONTROL fermionic holes do not give these levels", abs(ev - union(-1)).max() > .1, f"{abs(ev - union(-1)).max():.2f}")
    b = [min(lattice(g, 2, u, stat=s)[0] for u in F) - lattice(g, 2, (1,) * 6, stat=s)[0] for s in (1, -1)]
    check("bosons: no field is lowest; CONTROL fermions: a field is lower", abs(b[0]) < 1e-9 and b[1] < -.1, f"{b[0]:.3f} {b[1]:.3f}")
    vec = np.linalg.eigh(M)[1][:, 0]; Psi = lin(*[(vec[ix[k]], states[k]) for k in keys])
    cor = [dot(T(g, l, Psi, holes='D'), T(g, m, Psi, holes='D')).real for l, m in ((0, 3), (1, 4), (2, 5))]
    check("pair correlation <D_l* D_l'> of disjoint edges > 0", min(cor) > .01, " ".join(f"{c:.4f}" for c in cor))
    # bare pairs
    print("C. bare pairs: Y = exp(i eps (G_0+G_3)) on the matching {01},{23}, eps = 0.6")
    def q(l, x, dag=False):
        v, w = E[l]; r = {}
        for mask, a in x.items():
            for c, (i, j) in ((rt2, (2 * v, 2 * w + 1)), (-rt2, (2 * v + 1, 2 * w))):     # singlet = (v up, w down) - (v down, w up)
                one = (cre(mask, j), i, cre) if dag else (ann(mask, i), j, ann)
                if one[0] is None: continue
                two = one[2](one[0][0], one[1])
                if two: add(r, two[0], a * c * one[0][1] * two[1])
        return clean(r)
    G = lambda l, x: lin((1, T(g, l, q(l, x), holes='D*')), (1, q(l, T(g, l, x, holes='D'), dag=True)))
    def Y(l, x, e):                                # exponential series (G_l has norm 1)
        r, z = dict(x), dict(x)
        for k in range(1, 30): z = lin((1j * e / k, G(l, z))); r = lin((1, r), (1, z))
        return r
    Pr = lambda x: P(g, 3, P(g, 2, P(g, 1, P(g, 0, x))))
    eps = .6; dev = 0
    for k in keys[::5]:
        x = states[k]; y = Pr(Y(0, q(0, Y(0, x, eps)), -eps)); d = lin((1, y), (-1j * np.sin(eps), T(g, 0, x, holes='D')))
        dev = max(dev, max(map(abs, d.values())) if d else 0)
    check("Lemma: P Y* q_l Y P = i sin(eps) D_l P", dev < 1e-10, f"{dev:.1e}")
    YP = Y(0, Y(3, Psi, eps), eps); c1, c0 = dot(q(0, YP), q(3, YP)).real, dot(q(0, Psi), q(3, Psi)).real
    check("bare pair correlation in Y Psi = sin^2(eps) <D* D'>", abs(c1 - np.sin(eps) ** 2 * cor[0]) < 1e-10, f"{c1:.5f}")
    check("CONTROL eps = 0: the bare pair correlation vanishes", abs(c0) < 1e-12, f"{c0:.1e}")

def splus(g, x):
    r = {}
    for k, a in x.items():
        for o in range(g.no):
            y = ann(k, 2 * o + 1)
            if y is None: continue
            z = cre(y[0], 2 * o)
            if z: add(r, z[0], a * y[1] * z[1])
    return clean(r)

triangle(); k4()
print(f"peak {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6:.0f} MB")
print("RESULT electrons.py:", "all tests as expected" if not bad else f"{len(bad)} UNEXPECTED: {bad}")
sys.exit(bool(bad))
