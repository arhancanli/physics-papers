"""The circuit as a random process with errors. Every rotation block acts on a qubit that was never used before, so each final bit pattern has one path:
it can be drawn forwards, and its amplitude can be computed backwards, for any pattern of Pauli errors. No state vector is stored; 96 qubits are no problem."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from state import *
class Paths:
    def __init__(s, T, y, role=None, eps=0.):
        """eps: every rotation inside a block and every CZ too large by the factor 1 + eps (same sign everywhere): a coherent error"""
        s.eps = eps; s.T = T; N = T.N; s.N = N; s.y = y; s.w = weights(T, y); C = circuit(T, y); s.role = role
        if role is not None: C += [("G", ("cx", x, 2 * N + x)) for x in range(N) if x % 3 != role]
        s.C = C; s.nq = 4 * N; s.L, s.per = depth(C); s.two = two(C); last = [0] * s.nq; slot = [None] * s.nq; s.slots = []; t = [0] * s.nq; s.steps = []; g2 = 0
        def err(q, l):      # errors on q since its last gate: (qubit, gate after which, layers waited)
            s.slots.append((q, slot[q], l - last[q])); return ("err", q, len(s.slots) - 1)
        for st in C:
            out = []
            for g in (st[2] if st[0] == "B" else [st[1]]):
                if g[0] != "ry":
                    l = max(t[g[1]], t[g[2]]) + 1; out += [err(g[1], l), err(g[2], l)]; t[g[1]] = t[g[2]] = l
                    for i, q in enumerate(g[1:3]): last[q] = l; slot[q] = (g2, i)
                    g2 += 1
                out.append(g)
            s.steps.append((st[1] if st[0] == "B" else None, out))
        s.fin = [err(q, s.L) for q in range(s.nq)]; s.ng = g2
    def noise(s, n, rng, p2=0., pm=0., pr=0., eta=None):
        """p2 error probability of a two-qubit gate (15 Paulis), pm of one qubit in one layer (X, Y, Z), pr of a reading; eta (qubits, n): slow drift, phase of |1> per layer"""
        s.eta = eta
        G = np.where(rng.random((s.ng, n)) < p2, rng.integers(1, 16, (s.ng, n)), 0).astype(np.uint8); s.X = []; s.Z = []; s.ner = (G > 0).sum(0)
        for j, (q, a, wait) in enumerate(s.slots):
            e = np.zeros(n, np.uint8)
            if a: e ^= (G[a[0]] >> (2 * a[1])) & 3
            if wait and pm:
                h = rng.random(n) < .75 * (1 - (1 - 4 * pm / 3) ** wait); e ^= np.where(h, rng.integers(1, 4, n), 0).astype(np.uint8); s.ner = s.ner + h
            if j >= len(s.slots) - s.nq and pr: e ^= np.where(rng.random(n) < pr, 3, 0).astype(np.uint8)
            s.X.append(np.flatnonzero(e & 1)); s.Z.append(np.flatnonzero(e & 2))
        s.n = n
    def _vec(s, t, steps, b0, ctl):
        v0 = 1. - b0; v1 = b0 * 1.; ph = np.exp(1j * math.pi * (1 + s.eps)) if s.eps else -1.
        if s.eps or s.eta is not None: v0 = v0 + 0j; v1 = v1 + 0j
        for g, c in zip(steps, ctl):
            if g[0] == "err":
                if g[1] == t:
                    z = s.Z[g[2]]; x = s.X[g[2]]; v1[z] *= -1; v0[x], v1[x] = v1[x].copy(), v0[x].copy()
                    if s.eta is not None: v1 = v1 * np.exp(1j * s.eta[t] * s.slots[g[2]][2])
            elif g[0] == "cz": v1 = v1 * np.where(c == 1, ph, 1.)
            else:
                h = (g[2] if g[0] == "ry" else g[3] * (1 + s.eps) * (1. - 2. * c)) / 2; co = np.cos(h); si = np.sin(h); v0, v1 = co * v0 - si * v1, si * v0 + co * v1
        return v0, v1
    def draw(s, rng):
        B = np.zeros((s.nq, s.n), np.uint8); s.start = {}
        for t, steps in s.steps:
            if t is not None: s.start[t] = B[t].copy()
            ctl = []
            for g in steps:
                c = None
                if g[0] == "err":
                    if g[1] != t: B[g[1], s.X[g[2]]] ^= 1
                elif t is None:
                    if g[0] == "cx": B[g[2]] ^= B[g[1]]
                elif g[0] != "ry": c = B[g[1]].copy()
                ctl.append(c)
            if t is not None: v0, v1 = s._vec(t, steps, s.start[t], ctl); B[t] = rng.random(s.n) >= abs(v0) ** 2
        for _, q, j in s.fin: B[q, s.X[j]] ^= 1
        return B
    def amp(s, B):
        B = B.copy(); A = np.ones(s.n, complex if s.eps or s.eta is not None else float)
        def undo(g):
            if s.eta is not None: A[:] = A * np.exp(1j * s.eta[g[1]] * s.slots[g[2]][2] * B[g[1]])
            i = s.X[g[2]]; B[g[1], i] ^= 1; z = s.Z[g[2]]; A[z] *= 1. - 2. * B[g[1], z]
        for g in s.fin: undo(g)
        for t, steps in reversed(s.steps):
            ctl = []; e = None if t is None else B[t].copy()
            for g in reversed(steps):
                c = None
                if g[0] == "err":
                    if g[1] != t: undo(g)
                elif t is None:
                    if g[0] == "cx": B[g[2]] ^= B[g[1]]
                    else: A *= np.where(B[g[1]] & B[g[2]], np.exp(1j * math.pi * (1 + s.eps)) if s.eps else -1., 1.)
                elif g[0] != "ry": c = B[g[1]].copy()
                ctl.append(c)
            if t is not None: v0, v1 = s._vec(t, steps, s.start[t], ctl[::-1]); A *= np.where(e == 1, v1, v0); B[t] = s.start[t]
        return A * (B == 0).all(0)
    # ---- observables as bit flips
    def ratio(s, B, A, flips, ok):
        C = B.copy()
        for q, m in flips: C[q] ^= m.astype(np.uint8)
        return np.where(ok, s.amp(C) / A, 0.).real
    def pairs(s, B, A, G=0, rng=None):
        """setting Q: for each bond between the two roles the local value of sign kappa q_x q_z; G > 0: also G random disjoint pairs of bonds, number conserving part"""
        T = s.T; N = s.N; one = np.ones(s.n, np.uint8); F = []
        for i in T.valid:
            x, z, k = T.bonds[i]
            if (x % 3 == s.role) == (z % 3 == s.role): continue
            r2 = z if x % 3 == s.role else x; fl = [(x, one), (z, one)] + ([(N + x, one), (N + z, one), (3 * N + r2, one)] if k else []); F.append((x, z, k, fl, (B[2 * N + x] == 0) & (B[2 * N + z] == 0), 1. if x % 3 == s.role else -1.))
        R = np.array([sg * s.ratio(B, A, fl, ok) for x, z, k, fl, ok, sg in F]); kind = np.array([f[2] for f in F]); g = None
        if G:
            P = [(a, b) for a in range(len(F)) for b in range(a) if not set(F[a][:2]) & set(F[b][:2])]; pick = rng.choice(len(P), min(G, len(P)), replace=False); g = []
            for j in pick:
                a, b = P[j]; dn = sum(1 - 2 * B[x].astype(int) for x in F[a][:2] + F[b][:2]); g.append(F[a][5] * F[b][5] * s.ratio(B, A, F[a][3] + F[b][3], F[a][4] & F[b][4] & (dn == 0)))
            g = np.array(g)
        return R, kind, g
def patterns(T, w, sig, may, must):
    """all packings (key n | d << N) whose occupied sites x have spin sig[x]; amplitude divided by the product of the empty weights"""
    sig, may, must = ([int(v) for v in q] for q in (sig, may, must)); N = T.N; K = np.zeros(1, U); A = np.ones(1); seen = set(); R = w[:, :2] / np.maximum(w[:, 2:3], 1e-300)
    for k, t in sorted(T.tri[1:] + [T.tri[0]], key=lambda q: min(q[1])):
        root = k == 0 and t == T.up[0]; pt = []
        if root:
            for m in range(8):
                o = [t[i] for i in range(3) if m >> i & 1]
                if all(sig[x] == 0 and may[x] for x in o): pt.append((o, 1.))
        else:
            pt.append(([], 1.))
            for a in range(3):
                x, z = t[a], t[(a + 1) % 3]
                if sig[x] != sig[z] and may[x] and may[z]: pt.append(([x, z], (1 - 2 * sig[x]) / math.sqrt(2)))
        nk = []; na = []
        for o, f in pt:
            m = np.ones(len(K), bool); b = 0
            for x in o: b |= 1 << x; f = f * R[x, k]
            m &= (K & U(b)) == 0
            for x in t:
                if x in seen and must[x] and x not in o: m &= (K >> U(x)) & U(1) == 1
            nk.append(K[m] | U(b) | (U(b << N) if k else U(0))); na.append(A[m] * f)
        K = np.concatenate(nk); A = np.concatenate(na); seen |= set(t)
    o = np.argsort(K); return K[o], A[o]
def gweights(T, w, n, s, loops=None):
    """expected value of the product of the corrected label readings for the outcome (n, s), for each hexagon (or each set of sites in loops)"""
    loops = T.hexa if loops is None else loops; out = np.zeros((len(loops), n.shape[1]))
    for j in range(n.shape[1]):
        K, A = patterns(T, w, s[:, j], n[:, j], n[:, j])
        if len(K) < 2: continue
        nn = (A ** 2).sum()
        for i, h in enumerate(loops):
            k2 = K ^ U(sum(1 << (T.N + x) for x in h)); q = np.searchsorted(K, k2); q[q == len(K)] = 0; out[i, j] = (A * A[q] * (K[q] == k2)).sum() / nn
    return out
