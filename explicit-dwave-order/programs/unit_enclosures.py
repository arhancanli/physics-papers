#!/usr/bin/env python3
"""Certified enclosures of all numbers of one plaquette with its localised electron (Table 2, Section 10.2).
Ball arithmetic (python-flint) from exact rational matrices; no pads and no floating-point input.  usage: unit_enclosures.py [--json FILE]
Method.  k conserves the number N of mobile electrons, so k = K_N (x) 1 + 1 (x) [(V/2)(N-4) tau - t_p tau^x] - (E_4-t_p).
K_N is written in the orbitals A=(c0-c2)/r2, A'=(c0+c2)/r2, E=(c1-c3)/r2, E'=(c1+c3)/r2: hopping -2(A'^*E'+h.c.), and all matrix elements are
rational.  Blocks: numbers of up and down electrons, parities of n_A and n_E (the reflections r02, r13); at most 10 states each.
Eigenvalues and eigenvectors of the blocks: certified enclosures of FLINT (acb_mat.eig).  V is ONE BALL that contains the whole window
[V_c-8.5e-6, V_c].  Functions of s are finite sums of exponentials and are integrated exactly; norms are bounded by Cholesky factorisation in balls."""
import sys, json, itertools
import numpy as np
from flint import arb, acb_mat, arb_mat, fmpq, ctx
ctx.prec = 160
U, TP, WIN = 5, 6, arb("8.5e-6")
A1, B1, E1, F1, A2, B2, E2, F2 = range(8)                 # A,A',E,E' for spin up (1) and down (2)
SIGMA = [(A1, 1), (A2, 1), (E1, 1), (E2, 1), (A1, 0), (A2, 0), (E1, 0), (E2, 0)]      # the eight letters: (mode, 1=creator)
half = fmpq(1, 2)
def op(vec, mode, cre):
    out = {}
    for s, x in vec.items():
        if (s >> mode & 1) != cre: out[s ^ (1 << mode)] = -x if bin(s & ((1 << mode) - 1)).count("1") & 1 else x
    return out
def add(a, b, f=1):
    for s, x in b.items(): a[s] = a[s] + f * x if s in a else f * x
    return a
def dot(a, b):
    r = arb(0)
    for s, x in a.items():
        if s in b: r += x * b[s]
    return r
def bits(s, ms): return sum(s >> m & 1 for m in ms)
def K(vec):                                                 # hopping + U sum (n-1/2)(n-1/2), exact
    out = {}
    for s, x in vec.items():
        v = {s: x}
        diag = half * U * (bits(s, (A1, B1)) * bits(s, (A2, B2)) + bits(s, (E1, F1)) * bits(s, (E2, F2))) - half * U * bin(s).count("1") + U
        add(out, {s: x * diag})
        for a, b in ((B1, F1), (B2, F2)):
            add(out, op(op(v, b, 0), a, 1), -2); add(out, op(op(v, a, 0), b, 1), -2)
        for p, q, r, t in ((A1, B1, A2, B2), (E1, F1, E2, F2)):          # (U/2) X_up X_down, X=A'^*A+h.c.
            y = add(op(op(v, r, 0), t, 1), op(op(v, t, 0), r, 1))
            add(out, add(op(op(y, p, 0), q, 1), op(op(y, q, 0), p, 1)), half * U)
    return {s: x for s, x in out.items() if x != 0}
def lo(x): return x.lower()
def up(x): return x.upper()
def key(s): return bits(s, range(4)), bits(s, range(4, 8)), bits(s, (A1, A2)) & 1, bits(s, (E1, E2)) & 1
class Block:
    def __init__(self, st):
        self.st, n = st, len(st); self.ix = {s: i for i, s in enumerate(st)}
        M = arb_mat(n, n)
        for j, s in enumerate(st):
            for t, x in K({s: fmpq(1)}).items(): M[self.ix[t], j] = arb(x)          # KeyError if the block were not invariant
        self.vec = None
        try:
            if n == 1: self.E, self.vec = [M[0, 0]], [[arb(1)]]
            else:
                E, R = acb_mat(M).eig(right=True); self.E, self.vec = [], []
                for j in range(n):
                    c = [R[i, j] for i in range(n)]; p = max(c, key=lambda z: float(abs(z).mid())); c = [(z / p).real for z in c]
                    nn = sum((z * z for z in c), arb(0)).sqrt(); self.vec.append([z / nn for z in c]); self.E.append(E[j].real)
        except ValueError:                                  # equal eigenvalues: enclose them by Ostrowski's theorem for Q^T M Q, Q nearly orthogonal
            self.vec = None; Q = np.linalg.eigh(np.array([[float(M[i, j].mid()) for j in range(n)] for i in range(n)]))[1]
            Q = arb_mat([[arb(float(x)) for x in r] for r in Q]); D, G = Q.transpose() * M * Q, Q.transpose() * Q
            off = up(up(sum((D[i, j] * D[i, j] for i in range(n) for j in range(n) if i != j), arb(0))).sqrt()); de = up(up(sum(((G[i, j] - (i == j)) * (G[i, j] - (i == j)) for i in range(n) for j in range(n)), arb(0))).sqrt())
            assert de < 1e-10
            self.low = [Q[i, 0] for i in range(n)]              # approximate vector of the lowest eigenvalue
            self.E = [(D[i, i] + arb(0, off)) / (1 + arb(0, de)) for i in range(n)]
        assert len(self.E) == n and (sum(self.E, arb(0)) - M.trace()).contains(0)
        if self.vec:                                        # own test: residual, orthonormality
            for a in range(n):
                va = {s: self.vec[a][i] for i, s in enumerate(st)}; r = add(K(va), va, -self.E[a])
                assert all(x.contains(0) and x.rad() < 1e-30 for x in r.values())
                assert all((sum((p * q for p, q in zip(self.vec[a], self.vec[b])), arb(0)) - (a == b)).contains(0) for b in range(n))
def chol(M, n):                                             # None if positivity is not proved
    L = [[arb(0)] * n for _ in range(n)]
    for j in range(n):
        d = M[j][j] - sum((L[j][k] * L[j][k] for k in range(j)), arb(0))   # (not **2: that is nan for a ball that contains 0)
        if not d > 0: return None
        L[j][j] = d.sqrt()
        for i in range(j + 1, n): L[i][j] = (M[i][j] - sum((L[i][k] * L[j][k] for k in range(j) if not (L[i][k].is_zero() or L[j][k].is_zero())), arb(0))) / L[j][j]
    return L
def lmax_up(M):                                             # certified upper bound of the largest eigenvalue, block by block
    n = len(M); left, best = set(range(n)), arb(0)
    while left:
        comp, todo = set(), [left.pop()]
        while todo:
            i = todo.pop(); comp.add(i)
            for j in [j for j in left if not M[i][j].is_zero()]: left.discard(j); todo.append(j)
        c = sorted(comp); S = [[M[i][j] for j in c] for i in c]
        t = float(np.linalg.eigvalsh(np.array([[float(x.mid()) for x in r] for r in S]))[-1]); eps = 1e-9
        while True:
            tt = arb(t + eps * (1 + abs(t)))
            if chol([[(tt if i == j else arb(0)) - (S[i][j] + S[j][i]) / 2 for j in range(len(c))] for i in range(len(c))], len(c)): break
            eps *= 3; assert eps < 1e-2
        if tt > best: best = tt
    return best
def build(cells=96):
    ctx.prec = 160; N = {}; blocks = {}
    for s in range(256): blocks.setdefault(key(s), []).append(s)
    B = {q: Block(st) for q, st in blocks.items()}
    lev = {n: sorted(((e, q, i) for q, b in B.items() if q[0] + q[1] == n for i, e in enumerate(b.E)), key=lambda z: float(z[0].mid())) for n in range(9)}
    g, E0 = {}, {}
    for m in (-1, 0, 1):
        n = 4 + 2 * m; e, q, i = lev[n][0]; E0[n] = e
        assert all(e < x[0] for x in lev[n][1:]) and B[q].vec is None and i == 0            # simple; its block has equal eigenvalues higher up
        w = {s: x for s, x in zip(B[q].st, B[q].low)}; r = add(K(w), w, -e); nn = dot(w, w).sqrt()
        err = up(2 * up(dot(r, r)).sqrt() / nn / (min((x[0].lower() for x in lev[n][1:]), key=float) - e))       # |f - w/|w|| <= sqrt(2) residual/gap
        assert err < 1e-10; g[m] = {s: x / nn + arb(0, err) for s, x in w.items()}
    tp = arb(TP); Vc = ((tp + E0[2] - E0[4]) ** 2 - tp ** 2).sqrt()
    V = Vc - WIN / 2 + arb(0, up(WIN / 2 * arb("1.0000001")))
    R = lambda n, v=V: (tp ** 2 + (v * n) * (v * n) / 4).sqrt()
    # ---- levels (Gamma, Gamma_e): V is the ball of the window
    exc = lambda n: [x[0] - E0[4] + tp - R(n - 4) for x in lev[n]]
    mn = lambda xs: min((lo(x) for x in xs), key=lambda z: float(z))
    N["Vc"] = Vc
    N["Gamma"] = mn(exc(1) + exc(3) + exc(5) + exc(7)); lows = {n: mn(exc(n)) for n in range(9)}
    locex = min(float(lo(2 * R(n - 4))) for n in (2, 4, 6))
    N["Gamma_e"] = mn(exc(0) + exc(8) + exc(2)[1:] + exc(4)[1:] + exc(6)[1:]); assert N["Gamma_e"] < locex - 1
    assert (E0[2] - E0[6]).contains(0)
    # ---- localised electron: eigenvectors (amplitudes on p, p') of (V/2)n tau - t_p tau^x, energies -R, +R
    def loc(n):
        a, r = V * n / 2, R(n); q = ((a + r) * (a + r) + tp * tp).sqrt(); return [(-r, (tp / q, (a + r) / q)), (r, ((a + r) / q, -tp / q))]
    LOC = {n: loc(n) for n in range(-4, 5)}; chi = {m: LOC[2 * m][0][1] for m in (-1, 0, 1)}
    d2 = lambda x, y: x[0] * y[0] + x[1] * y[1]
    # ---- letters on f_m : list of (gamma, amplitude) labelled by the eigenvector, so that overlaps are sums over common labels
    amp, raw = {}, {}
    for l, (mo, cr) in enumerate(SIGMA):
        for m in (-1, 0, 1):
            v = op(g[m], mo, cr); raw[l, m] = v; b = B[key(next(iter(v)))]; n = 2 * m + (1 if cr else -1); assert b.vec
            co = [sum((x * b.vec[a][b.ix[s]] for s, x in v.items()), arb(0)) for a in range(len(b.st))]
            amp[l, m] = {(tuple(b.st), a, z): (b.E[a] - E0[4] + tp + LOC[n][z][0], co[a] * d2(LOC[n][z][1], chi[m])) for a in range(len(b.st)) for z in (0, 1)}
    def word(p, q):                                         # <p| e^{-sk} |q> = sum r e^{-s gamma}
        return [(ga, x * amp[q][lab][1]) for lab, (ga, x) in amp[p].items() if lab in amp[q]]
    bar = lambda l: (l + 4) % 8
    ev = lambda f, s: sum((r * (-ga * s).exp() for ga, r in f), arb(0))
    prod = lambda f, h: sum((r * t / (a + b) for a, r in f for b, t in h), arb(0))
    # ---- rho: all sixteen words agree up to a sign
    rho = word((bar(0), 0), (3, -1))                        # <f_0| A*_up e^{-sk} E*_down |f_-1>
    if ev(rho, arb(0)) < 0: rho = [(a, -r) for a, r in rho]
    same = 0
    for i, j in ((0, 3), (3, 0), (1, 2), (2, 1)):
        for sh in (0, 4):
            for m in (-1, 0):
                a, b = (m + 1, m) if sh == 0 else (m, m + 1)
                w = word((bar(i + sh), a), (j + sh, b)); r0 = dict((float(x.mid()).__round__(9), r) for x, r in rho)
                sg = 1 if ev(w, arb(0)) > 0 else -1
                assert len(w) == len(rho) and all((sg * r - r0[float(x.mid()).__round__(9)]).contains(0) for x, r in w); same += 1
    for i in range(8):                                       # and all other words of two equal types vanish between the three levels
        for j in range(8):
            if (i < 4) == (j < 4) and not ((SIGMA[i][0] ^ SIGMA[j][0]) & 2 and (SIGMA[i][0] ^ SIGMA[j][0]) & 4):
                for m in (-1, 0):
                    a, b = (m + 1, m) if i < 4 else (m, m + 1)
                    assert all(r.is_zero() for _, r in word((bar(i), a), (j, b)))
    N["words"] = same
    N["J"] = J = 4 * prod(rho, rho)
    DD = {(l, m): word((l, m), (l, m)) for l in range(8) for m in (-1, 0, 1)}
    phi = lambda m, n: sum((prod(DD[l, m], DD[l, n]) for l in range(8)), arb(0))
    c0, p01, p11, p1m = phi(0, 0), phi(0, 1), phi(1, 1), phi(1, -1)
    assert (phi(0, -1) - p01).contains(0) and (phi(-1, -1) - p11).contains(0) and (phi(-1, 1) - p1m).contains(0)
    N["c0/J"], N["e/J"], N["g/J"], N["Delta"] = c0 / J, (p01 - c0) / J, ((p11 + p1m) / 2 - 2 * p01 + c0) / J, (p11 - p1m) / 2 / J
    ell = arb("1.25") / arb("0.70249"); N["ell"] = ell
    N["khat"] = 4 * sum((r * t / (a + b) * (1 - (-(a + b) * ell).exp()) for a, r in rho for b, t in rho), arb(0))
    N["r0"] = sum((r / a * (1 - (-a * ell).exp()) for a, r in rho), arb(0))
    # ---- the pair field
    def Phi(v, dag):                                          # D = 2(E_dn A_up + A_dn E_up)
        o = {}
        for x, y in ((E2, A1), (A2, E1)): add(o, op(op(v, y, 0), x, 0) if not dag else op(op(v, x, 1), y, 1), 2)
        return o
    PHI = {m: add(Phi(g[m], 0), Phi(g[m], 1)) for m in (-1, 0, 1)}
    me = {(a, b): dot(g[a], PHI[b]) * d2(chi[a], chi[b]) for a in (-1, 0, 1) for b in (-1, 0, 1)}
    N["c_D"] = abs(me[0, -1]); assert (abs(me[1, 0]) - N["c_D"]).contains(0)
    N["GPhiP"] = lmax_up([[dot(PHI[a], PHI[b]) * d2(chi[a], chi[b]) - sum((me[c, a] * me[c, b] for c in (-1, 0, 1)), arb(0)) for b in (-1, 0, 1)] for a in (-1, 0, 1)]).sqrt()
    # ---- norms.  Gram matrix of the 24 vectors l f_m ; sign s_l = + for creators, - for annihilators
    sg = [1] * 4 + [-1] * 4; idx = [(l, m) for l in range(8) for m in (-1, 0, 1)]
    zero = lambda x, y: x is None or y is None or not (x.keys() & y.keys())
    Gr = {(p, q): (arb(0) if zero(raw[p], raw[q]) else dot(raw[p], raw[q]) * d2(chi[p[1]], chi[q[1]])) for p in idx for q in idx}
    env = {(l, e): next(iter(op({e: 1}, SIGMA.index((mo, 1)), 1 - cr).items()), None) for l, (mo, cr) in enumerate(SIGMA) for e in range(16)}
    def with_env(G):                                          # || sum_l s_l (l w_m) (x) (partner of l on four normalised modes) ||^2, dimension 48
        M = [[arb(0)] * 48 for _ in range(48)]
        for (p, q), x in G.items():
            if x.is_zero(): continue
            for e in range(16):
                a = env[p[0], e]
                if a is None: continue
                for f in range(16):
                    b = env[q[0], f]
                    if b is not None and a[0] == b[0]: M[16 * p[1] + 16 + e][16 * q[1] + 16 + f] += sg[p[0]] * sg[q[0]] * a[1] * b[1] * x
        return lmax_up(M)
    N["c_P"] = with_env(Gr).sqrt()
    nine = list(itertools.product((-1, 0, 1), repeat=2))
    N["t_P"] = lmax_up([[sum((sg[l] * sg[k] * Gr[(l, a), (k, c)] * Gr[(bar(l), b), (bar(k), d)] for l in range(8) for k in range(8)
                              if not (Gr[(l, a), (k, c)].is_zero() or Gr[(bar(l), b), (bar(k), d)].is_zero())), arb(0)) for c, d in nine] for a, b in nine]).sqrt()
    L = chol([[Gr[p, q] + (arb("1e-6") if p == q else 0) for q in idx] for p in idx], 24)   # l f_m = row (l,m) of L up to an isometry; the shift only raises the norm
    for nm, s in (("t_M", sg), ("t_C", [1] * 8)):
        rows = [[sum((s[l] * L[3 * l + m + 1][p] * L[3 * l + n + 1][r] for l in range(8)), arb(0)) for m in (-1, 0, 1) for r in range(24)] for p in range(24) for n in (-1, 0, 1)]
        rows = [[(j, x) for j, x in enumerate(r) if not x.is_zero()] for r in rows]; W = [[arb(0)] * 72 for _ in range(72)]
        for r in rows:
            for i, x in r:
                for j, y in r: W[i][j] += x * y
        N[nm] = lmax_up(W).sqrt()
    # ---- functions alpha, B (Section 8) and their integrals against rho: nodes s_i = i h, piecewise linear majorants
    AL = {m: [(2 * ga, r) for l in range(8) for ga, r in DD[l, m]] for m in (-1, 0, 1)}
    top = lambda xs: max(xs, key=lambda z: float(up(z)))
    alpha = lambda s: top([up(ev(AL[m], s)) for m in AL]).sqrt()
    mom = lambda p, s: 4 * top([up(sum((r * (ga / 2) ** p * (-ga * s).exp() for ga, r in AL[m]), arb(0))) for m in AL]).sqrt()   # >= norm of the derivative of order p/2
    def Bv(v):
        G = {}
        w = {}
        for l in range(8):
            for m in (-1, 0, 1):
                b = B[key(next(iter(raw[l, m])))]; n = 2 * m + (1 if l < 4 else -1)
                co = [sum((x * b.vec[a][b.ix[s]] for s, x in raw[l, m].items()), arb(0)) * (-(b.E[a] - E0[4] + tp) * v).exp() for a in range(len(b.st))]
                hub = {s: sum((co[a] * b.vec[a][i] for a in range(len(b.st))), arb(0)) for i, s in enumerate(b.st)}
                c = [(d2(LOC[n][z][1], chi[m]) * (-LOC[n][z][0] * v).exp(), LOC[n][z][1]) for z in (0, 1)]
                w[l, m] = ({k: op(hub, *SIGMA[k]) for k in range(8)}, tuple(sum((x * y[i] for x, y in c), arb(0)) for i in (0, 1)))
        for p in idx:
            for q in idx:
                x = arb(0)
                for l in range(8):
                    a, b = w[l, p[1]], w[l, q[1]]
                    if not zero(a[0][p[0]], b[0][q[0]]): x += dot(a[0][p[0]], b[0][q[0]]) * d2(a[1], b[1])
                G[p, q] = x
        return with_env(G).sqrt()
    h = ell / cells; s = [h * i for i in range(cells + 1)]
    r2 = lambda t: sum((abs(r) * ga ** 2 * (-ga * t).exp() for ga, r in rho), arb(0))
    rn = [ev(rho, t) for t in s]; an = [alpha(t) for t in s]; bn = [Bv(t) for t in s]
    ru = [(up(rn[i] + h * h / 8 * r2(s[i])), up(rn[i + 1] + h * h / 8 * r2(s[i]))) for i in range(cells)]
    assert all(lo(rn[i]) - h * h / 8 * r2(s[i]) > 0 and lo(rn[i + 1]) - h * h / 8 * r2(s[i]) > 0 for i in range(cells))        # rho>0 on [0,ell]
    simp = lambda x, y: h / 6 * (x[0] * y[0] + (x[0] + x[1]) * (y[0] + y[1]) + x[1] * y[1])                                    # integral of a product of two linear functions
    tot = {k: arb(0) for k in ("rho*beta1", "rho*int_alpha", "rho*alpha*(ell-s)/2", "rho*alpha", "rho_check")}; ia = ib = arb(0)
    for i in range(cells):
        ia2 = ia + h / 2 * (an[i] + an[i + 1]); ex = h / 4 * (an[i] - an[i + 1])                 # alpha is convex (max of roots of log-convex sums) and decreasing
        ib2 = ib + h / 2 * (bn[i] + bn[i + 1]) + h ** 3 / 6 * mom(4, s[i]); ey = h * h / 4 * mom(2, s[i])
        tot["rho*beta1"] += simp(ru[i], (ib + ey, ib2 + ey)); tot["rho*int_alpha"] += simp(ru[i], (ia + ex, ia2 + ex))
        ra = (ru[i][0] * an[i], ru[i][1] * an[i + 1]); qq = h * h / 4 * abs(ru[i][0] - ru[i][1]) * abs(an[i] - an[i + 1]) / (h * h)     # product of two linear functions <= chord + |slopes| h^2/4
        tot["rho*alpha"] += simp(ru[i], (an[i], an[i + 1])); tot["rho*alpha*(ell-s)/2"] += simp((ra[0] + qq, ra[1] + qq), ((ell - s[i]) / 2, (ell - s[i + 1]) / 2))
        tot["rho_check"] += h / 2 * (ru[i][0] + ru[i][1]); ia, ib = ia2, ib2
    N.update({"int " + a: up(b) for a, b in tot.items()}); N["int_alpha(ell)"], N["beta1(ell)"] = up(ia), up(ib)
    N["alpha(0)"], N["B(0)"], N["rho(0)"] = an[0], bn[0], rn[0]
    N["_rho"], N["_B"], N["_alpha"], N["_s"] = rn, bn, an, s
    # ---- second order from scratch: 9 x 9 matrix in the variables of (1.4), compared with (3.9)
    dev = arb(0)
    for (a, b), (c, d) in itertools.product(nine, nine):
        x = sum((sg[l] * sg[k] * prod(word((l, a), (k, c)), word((bar(l), b), (bar(k), d))) for l in range(8) for k in range(8)), arb(0))
        q = lambda m: m * m
        y = c0 + (p01 - c0) * (q(a) + q(b)) + N["g/J"] * J * q(a) * q(b) - J * N["Delta"] * a * b if (a, b) == (c, d) else (J if (c - a, d - b) in ((1, -1), (-1, 1)) else arb(0))
        dv = up(abs(abs(x) - y)) if (a, b) != (c, d) else up(abs(x - y))
        if dv > dev: dev = dv
    N["h2_dev"] = dev
    # ---- glue lemma of 9.6 with repulsion 30, V in the window
    tab = {}
    for nu in range(5):
        c = []
        for n in range(9):
            r = R(n - 4); le = sorted([V * (n - 4) / 2 - r] * 2 + [V * (n - 4) / 2 + r] * 2, key=lambda z: float(z.mid()))
            c.append(lev[n][0][0] - V * n / 2 + sum(le[:nu], arb(0)) + 15 * nu * (nu - 1))
        tab[nu] = min(c, key=lambda z: float(lo(z)))
    for nu in (0, 2, 3, 4): N["glue%d" % nu] = lo(tab[nu] - tab[1])
    N["E3-(E2+E4)/2"] = lev[3][0][0] - (E0[2] + E0[4]) / 2
    N["slope"] = V / (tp ** 2 + V ** 2).sqrt()
    return N
if __name__ == "__main__":
    N = build()
    for k, v in N.items():
        if k[0] != "_": print("%-22s %s" % (k, v if isinstance(v, int) else v.str(12)))
    if "--json" in sys.argv:
        json.dump({k: ([x.str(30) for x in v] if isinstance(v, list) else v if isinstance(v, int) else [lo(v).str(30), up(v).str(30)]) for k, v in N.items()}, open(sys.argv[sys.argv.index("--json") + 1], "w"), indent=1)
    print("RESULT unit: all numbers of one plaquette enclosed for every V in [V_c-8.5e-6, V_c]")
