# Program 2. A second proof of the self-similar core collapse of a conducting gas (star clusters: n=0; dark matter: n=4).
# It shares with program 1 no code, and no step of the argument other than the end block (Lemmas 4.2-4.4 of the paper).
#
# Variables, prime = d/ds, s = ln x:  w = x m'/m,  U = V/w,  Z = z/w,  S = Q/w,  where V = m/(x u^2), z = -x u'/u,
# Q = c x^2 u^(1-n), be = 1-n.
#     w' = w(3-w-wU+2wZ),  U' = U(2w+wU-4),  Z' = Z(w+2wU-(be+2)wZ-4)+S*B,  S' = S(w+wU-(be+2)wZ-1),
#     B  = (6-al)/2-(3-al)(U-5Z).                                    (all right sides are polynomials)
# Method: one shot from the centre in ball arithmetic of 320 bits (Arb, through python-flint).  Each number is a
# polynomial of degree 4 in two shooting parameters p in [-1,1]^2 plus a remainder ball.  The step variable is treated by power series; the
# truncation error comes from a fixed point argument in l^1 of the tail (no enclosure over the step, no Lagrange remainder).
# At the end: an isolating block around the fixed point at infinity and a covering argument on the edges of the square of
# parameters (no Krawczyk test, no inverse of a derivative).
#
# usage: collapse_ball.py proof n                 the proof (n = 0 or 4), about two minutes and 100 MB
#        collapse_ball.py control n kind          kind = heat_sign, neighbour, shift=1e-10, small_block;
#                                              must end with ok=False expected_refusal=True, exit status 0.
#                                              A missing file or a crash gives a traceback and no RESULT line.
#        collapse_ball.py newton n                recomputes start_n0.json or start_n4.json (floating midpoints, no rigour)
import sys, json, math, os
from operator import mul as _mul
from flint import arb, arb_poly, arb_mat, ctx
HERE = os.path.dirname(os.path.abspath(__file__))
PREC = 320
ctx.prec = PREC
Z0_ = arb(0)

class Refused(RuntimeError):
    """the error bounds break down, or the orbit does not arrive: the proof does not go through (this is not a crash)"""

# ---------- ring of polynomials in (p1,p2), total degree <= DEG, plus remainder ball ----------
# Monomials (i,j,l): p1^i p2^j for l=0, and four extra linear error symbols q_l in [-1,1], l=1..4, that carry the accumulated
# error of the state as a parallelepiped (refolded with an orthogonal frame after each step, against wrapping).
def setdeg(D):
    global DEG, MON, IDX, NM, PAIRS, DG, BAD, QI
    DEG = D
    MON = [(i, d - i, 0) for d in range(D + 1) for i in range(d, -1, -1)] + [(0, 0, l) for l in (1, 2, 3, 4)]
    IDX = {(m[0], m[1]): k for k, m in enumerate(MON) if not m[2]}
    NM = len(MON)
    QI = list(range(NM - 4, NM))
    DG = [D + 1 if m[2] else m[0] + m[1] for m in MON]
    PAIRS = [[] for _ in MON]
    BAD = set()
    for i, a in enumerate(MON):
        for j, b in enumerate(MON):
            m = (a[0] + b[0], a[1] + b[1], a[2] + b[2])
            if m in MON and not (a[2] and b[2]): PAIRS[MON.index(m)].append((i, j))
            else: BAD.add((DG[i], DG[j]))
    BAD = sorted(BAD)
def fold(st):
    """state = poly(p) + C q + r, |q|<=1 : rewrite C q + r as F q' with F = (orthogonal frame) * diag(box)"""
    C = arb_mat([[x.c[k] for k in QI] for x in st])
    r = [x.r for x in st]
    cols = [[C[i, j].mid() for i in range(4)] for j in range(4)]
    nr = lambda v: sum([x * x for x in v], Z0_).sqrt().mid()
    unit = [[arb(1 if i == j else 0) for i in range(4)] for j in range(4)]
    cols = sorted(cols, key=lambda v: -float(nr(v).log()) if nr(v) > 0 else 1e9) + unit
    Q = []
    for v in cols:
        n0 = nr(v)
        if len(Q) == 4 or not n0 > 0: continue
        for _ in (0, 1):
            for q in Q:
                d = sum([x * y for x, y in zip(v, q)], Z0_)
                v = [(x - d * y).mid() for x, y in zip(v, q)]
        n1 = nr(v)
        if n1 > n0 * arb(10) ** -15: Q.append([(x / n1).mid() for x in v])
    M = arb_mat([[Q[j][i] for j in range(4)] for i in range(4)])
    Mi = M.inv()
    D = Mi * C
    box = [sum([D[i, j].abs_upper() + Mi[i, j].abs_upper() * r[j] for j in range(4)], Z0_).upper() for i in range(4)]
    out = []
    for i, x in enumerate(st):
        c = list(x.c)
        for j in range(4): c[QI[j]] = M[i, j] * box[j]
        out.append(T(c))
    return out
class T:
    __slots__ = ('c', 'r', 'n', 't')
    def __init__(self, c, r=Z0_):
        self.c = c
        self.r = r
        n = [Z0_] * (DEG + 2)
        for k in range(NM):
            n[DG[k]] = n[DG[k]] + c[k].abs_upper()
        self.n = [v.upper() for v in n]
        t = Z0_
        for v in self.n:
            t = t + v
        self.t = (t + r).upper()  # norm: bounds |value| for all p in the square
def const(x):
    return T([arb(x)] + [Z0_] * (NM - 1))
def lin(x, a, b, extra=None):
    c = [Z0_] * NM
    c[0] = arb(x)
    c[IDX[(1, 0)]] = arb(a)
    c[IDX[(0, 1)]] = arb(b)
    for m, v in (extra or {}).items():
        if m in IDX: c[IDX[m]] = arb(v)
    return T(c)
def add(a, b):
    return T([x + y for x, y in zip(a.c, b.c)], (a.r + b.r).upper())
def sub(a, b):
    return T([x - y for x, y in zip(a.c, b.c)], (a.r + b.r).upper())
def scal(a, q):
    q = arb(q)
    return T([x * q for x in a.c], (a.r * q.abs_upper()).upper())
def dot(x, y): return sum(map(_mul, x, y), Z0_)
def conv(F, G, k):
    """sum_{i=0}^{k} F[i] G[k-i] in the ring (dot products over i, one per pair of monomials)"""
    fs = F[:k + 1]
    gs = G[k::-1] if k < len(G) - 1 else G[::-1][-(k + 1):]
    if k == 0: gs = [G[0]]
    fc = list(zip(*[f.c for f in fs]))
    gc = list(zip(*[g.c for g in gs]))
    acc = []
    for q in range(NM):
        s = Z0_
        for (u, v) in PAIRS[q]: s = s + dot(fc[u], gc[v])
        acc.append(s)
    fn = list(zip(*[f.n for f in fs]))
    gn = list(zip(*[g.n for g in gs]))
    r = dot([f.r for f in fs], [g.t for g in gs]) + dot([f.t for f in fs], [g.r for g in gs])
    for d, e in BAD: r = r + dot(fn[d], gn[e])
    return T(acc, r.upper())
def mul(a, b):
    return conv([a], [b], 0)
def inverse(a):
    """1/a: a = a0(1+xi), |xi|<1; geometric series to degree DEG, rest bounded by |xi|^(DEG+1)/(1-|xi|)"""
    i0 = 1 / a.c[0]
    xi = sub(scal(a, i0), const(1))
    assert xi.t < arb(0.5), 'inverse'
    s = const(1)
    pw = const(1)
    for k in range(1, DEG + 1):
        pw = scal(mul(pw, xi), -1)
        s = add(s, pw)
    s = T(s.c, (s.r + xi.t ** (DEG + 1) / (1 - xi.t)).upper())
    return scal(s, i0)
def rng(a):
    """enclosure of the value for all p in the square"""
    t = Z0_
    for k in range(1, NM): t = t + a.c[k].abs_upper()
    return a.c[0] + arb(0, (t + a.r).upper())

# ---------- scalar majorants of the vector field; state order: w,U,B,S (step) or w,U,Z,S (centre) ----------
def field_maj(w, U, X, S, A1, A2, iA2, be, centre):
    if centre:
        Z = X
        B = A1 + A2 * (U + 5 * Z)
    else:
        B = X
        Z = (U + (A1 + B) * iA2) * arb(0.2)
    a = w * U
    b = w * Z
    bb = arb(abs(be + 2))
    fw = w * (3 + w + a + 2 * b)
    fU = U * (2 * w + a + 4)
    fZ = Z * (w + 2 * a + bb * b + 4) + S * B
    fS = S * (w + a + bb * b + 1)
    return [fw, fU, fZ if centre else A2 * (5 * fZ + fU), fS]
def tail(co, P, K, factor, frm):
    """co: 4 lists of ring elements, orders 0..K.  Finds rho with |tail| <= rho.
    factor bounds 1/(..) for all k>K; frm = first order of the nonlinearity that enters"""
    A1, A2, iA2, be, centre = P
    maj = [arb_poly([x.t for x in L]) for L in co]
    a1, a2, i2 = arb_poly([A1.t]), arb_poly([A2.t]), arb_poly([iA2.t])
    F = field_maj(*maj, a1, a2, i2, be, centre)
    tl = []
    for f in F:
        s = Z0_
        for k in range(frm, len(f)): s = s + f[k]
        tl.append(s.abs_upper())
    nm = []
    for L in co:
        s = Z0_
        for x in L: s = s + x.t
        nm.append(s.upper())
    rho = [(3 * factor * t).upper() + arb(2) ** (-PREC + 20) for t in tl]
    for it in range(40):
        F0 = field_maj(*nm, A1.t, A2.t, iA2.t, be, centre)
        F1 = field_maj(*[x + r for x, r in zip(nm, rho)], A1.t, A2.t, iA2.t, be, centre)
        need = [factor * (t + g - f) for t, f, g in zip(tl, F0, F1)]
        if all(q < r for q, r in zip(need, rho)): return rho
        rho = [max((2 * q).upper(), r) if not (q < r) else r for q, r in zip(need, rho)]
    raise Refused('tail bound failed')

def centre(al, c, be, x0, K, upper=None):
    """regular solution, series in tau=(x/x0)^2; returns state (w,U,B,S) at x0 and positivity facts on (0,x0]:
    lower bounds of Z/tau, (U-2Z)/tau, S/tau, w (their upper bounds are appended to the list upper, if given)"""
    A1 = scal(sub(const(6), al), 0.5)
    A2 = sub(const(3), al)
    iA2 = inverse(A2)
    TT = arb(x0) ** 2
    zero = const(0)
    w = [const(3)]
    U = [zero]
    Z = [zero]
    S = [zero]
    a = [zero]
    b = [zero]
    B = [A1]
    for k in range(1, K + 1):
        for L in (w, U, Z, S): L.append(zero)
        if k == 1:
            U[1] = const(TT / 9)
            S[1] = scal(c, TT / 3)
        else:
            # E2=2w+a-4 (order 0: 2), E4=w+a-(be+2)b-1 (order 0: 2); orders < k are known, order k of w,a,b multiplies U0=S0=0
            E2 = [sub(add(scal(w[j], 2), a[j]), const(4 if j == 0 else 0)) for j in range(k)] + [zero]
            E4 = [sub(sub(add(w[j], a[j]), scal(b[j], be + 2)), const(1 if j == 0 else 0)) for j in range(k)] + [zero]
            U[k] = scal(conv(U, E2, k), arb(1) / (2 * k - 2))
            S[k] = scal(conv(S, E4, k), arb(1) / (2 * k - 2))
        E3 = [sub(sub(add(w[j], scal(a[j], 2)), scal(b[j], be + 2)),
                const(4 if j == 0 else 0)) for j in range(k)] + [zero]
        B.append(zero)
        Z[k] = scal(add(conv(Z, E3, k), conv(S, B, k)), arb(1) / (2 * k + 1))  # S0=0, so B_k is not needed
        B[k] = scal(mul(A2, sub(U[k], scal(Z[k], 5))), -1)
        a.append(conv(w, U, k))
        b.append(conv(w, Z, k))
        E1 = [add(sub(const(3 if j == 0 else 0), add(w[j], a[j])), scal(b[j], 2)) for j in range(k + 1)]
        # order k: 2k w_k = 3 E1_k + ... with E1_k = (known) - w_k ; w[k]=0 in E1 now
        w[k] = scal(conv(w, E1, k), arb(1) / (2 * k + 3))
    # a and b at order k used w[k]=0 times U0=Z0=0: correct as they stand
    rho = tail([w, U, Z, S], (A1, A2, iA2, be, True), K, arb(1) / (2 * K + 2), K + 1)
    st = []
    for L, r in zip((w, U, Z, S), rho):
        s = zero
        for x in L: s = add(s, x)
        st.append(T(s.c, (s.r + r).upper()))
    # positivity on (0,x0]: Z/tau, (U-2Z)/tau, S/tau >0, w>0
    def low(L, r, k0):
        t = rng(L[k0])
        q = Z0_
        for x in L[k0 + 1:]: q = q + x.t
        if upper is not None: upper.append((t + q + r).upper())
        return (t - q - r).lower()
    UZ = [sub(u, scal(z, 2)) for u, z in zip(U, Z)]
    pos = [low(Z, rho[2], 1), low(UZ, rho[1] + 2 * rho[2], 1), low(S, rho[3], 1), low(w, rho[0], 0)]
    B_ = sub(A1, mul(A2, sub(st[1], scal(st[2], 5))))
    return fold([st[0], st[1], B_, st[3]]), (A1, A2, iA2, be, False), pos

def step(st, P, K, target, hmax, hfix=None):
    A1, A2, iA2, be, _ = P
    w, U, B, S = [[x] for x in st]
    a = []
    b = []
    Z = []
    E1 = []
    E2 = []
    E3 = []
    E4 = []
    zero = const(0)
    A1i = mul(A1, iA2)
    for k in range(K):
        z = add(U[k], mul(B[k], iA2))
        if k == 0: z = sub(z, A1i)
        Z.append(scal(z, arb(1) / 5))
        a.append(conv(w, U, k))
        b.append(conv(w, Z, k))
        wa = add(w[k], a[k])
        bb = scal(b[k], be + 2)
        o = 1 if k == 0 else 0
        E1.append(add(sub(const(3 * o), wa), scal(b[k], 2)))
        E2.append(sub(add(wa, w[k]), const(4 * o)))
        E3.append(sub(sub(add(wa, a[k]), bb), const(4 * o)))
        E4.append(sub(sub(wa, bb), const(o)))
        dU = conv(U, E2, k)
        dZ = add(conv(Z, E3, k), conv(S, B, k))
        q = arb(1) / (k + 1)
        w.append(scal(conv(w, E1, k), q))
        S.append(scal(conv(S, E4, k), q))
        U.append(scal(dU, q))
        B.append(scal(mul(A2, sub(scal(dZ, 5), dU)), q))
    # choose h (a plain dyadic number) from the size of the last coefficients
    h = hmax
    for k in (K - 1, K):
        m = max(float(x[k].t.log()) for x in (w, U, B, S))
        h = min(h, math.exp((-target * math.log(2) - m) / k))
    # the tail bound below holds or fails for any h
    h = arb(round(h * 2 ** 20)) / 2 ** 20 if hfix is None else hfix
    pw = arb(1)
    co = [[], [], [], []]
    for k in range(K + 1):
        for L, x in zip(co, (w, U, B, S)): L.append(scal(x[k], pw))
        pw = pw * h
    rho = tail(co, P, K, h / (K + 1), K)
    out = []
    for L, r in zip(co, rho):
        s = zero
        for x in L: s = add(s, x)
        out.append(T(s.c, (s.r + r).upper()))
    # positivity on the whole step: w,S,Z,U-2Z
    def rg(L, r):
        q = Z0_
        for x in L[1:]: q = q + x.t
        return (rng(L[0]) - q - r).lower()
    Zc = [scal(sub(add(u, mul(b_, iA2)), A1i if i == 0 else zero), arb(1) / 5) for i, (u, b_) in enumerate(zip(co[1],
            co[2]))]
    rz = (rho[1] + rho[2] * iA2.t) / 5
    UZ = [sub(u, scal(z, 2)) for u, z in zip(co[1], Zc)]
    pos = [rg(Zc, rz), rg(UZ, rho[1] + 2 * rz), rg(co[3], rho[3]), rg(co[0], rho[0])]
    return fold(out), h, pos

# ---------- polynomials in (e,sig,eta^,B^) for the block at infinity ----------
def padd(a, b, q=1):
    r = dict(a)
    for k, v in b.items(): r[k] = r[k] + q * v if k in r else q * v
    return r
def psc(a, q): return {k: v * q for k, v in a.items()}
def pmul(a, b, tr=None):
    r = {}
    for k, v in a.items():
        for l, x in b.items():
            if tr is not None and k[0] + k[1] + l[0] + l[1] > tr: continue
            m = (k[0] + l[0], k[1] + l[1], k[2] + l[2], k[3] + l[3])
            y = v * x
            r[m] = r[m] + y if m in r else y
    return r
def pdf(a, i):
    r = {}
    for k, v in a.items():
        if k[i]:
            m = list(k)
            m[i] -= 1
            r[tuple(m)] = v * k[i]
    return r
C0 = (0, 0, 0, 0)
def var(i):
    m = [0] * 4
    m[i] = 1
    return {tuple(m): arb(1)}
class Du:  # dual number: value ball and derivative ball in alpha
    __slots__ = ('v', 'd')
    def __init__(self, v, d=0):
        self.v = arb(v)
        self.d = arb(d)
    @staticmethod
    def up(o): return o if isinstance(o, Du) else Du(o)
    def __add__(s, o):
        o = Du.up(o)
        return Du(s.v + o.v, s.d + o.d)
    __radd__ = __add__
    def __neg__(s): return Du(-s.v, -s.d)
    def __sub__(s, o): return s + (-Du.up(o))
    def __rsub__(s, o): return Du.up(o) + (-s)
    def __mul__(s, o):
        o = Du.up(o)
        return Du(s.v * o.v, s.d * o.v + s.v * o.d)
    __rmul__ = __mul__
    def inv(s):
        i = 1 / s.v
        return Du(i, -s.d * i * i)
    def __truediv__(s, o): return s * Du.up(o).inv()
    def __rtruediv__(s, o): return Du.up(o) * s.inv()
def cst(x): return {C0: x if isinstance(x, Du) else arb(x)}
class Frame:  # fixed numbers: left eigenvectors of the slow 2x2 linear part at alpha=a0
    def __init__(self, a0):
        a0 = arb(a0).mid()
        self.a0 = a0
        w0 = 3 - a0
        U0 = (2 * a0 - 2) / w0
        # slow system with B=0: Z=Z0+dU/5
        # w'=w(3-w-wU+2wZ) : bracket derivative: d/dw = -(1+U0-2Z0) = -3/w0 , d/dU = -w0*(3/5)
        M11 = arb(-3)
        M12 = -w0 * w0 * arb(3) / 5
        M21 = U0 * (2 + U0)
        M22 = U0 * w0
        tr = M11 + M22
        de = M11 * M22 - M12 * M21
        q = (tr * tr - 4 * de).sqrt()
        self.Lp = (tr + q) / 2
        self.Lm = (tr - q) / 2
        # row vectors (1,mp),(1,mm)
        self.mp = ((self.Lp - M11) / M21).mid()
        self.mm = ((self.Lm - M11) / M21).mid()
def block_field(al, fr, be, Y, g, full, tr=None, Lam=None):
    """al: ball.  returns polynomials: Eta^' , e*B^' , sig', mu (e'=-e mu), w, Z, U-2Z"""
    M = lambda a, b: pmul(a, b, tr)
    w0 = 3 - al
    U0 = (2 * al - 2) / w0
    ZZ = (al - 2) / (2 * w0)
    A2 = w0
    e = var(0)
    sg = var(1)
    eta = padd(Y, var(2)) if full else Y
    B = padd(g, var(3)) if full else g
    dm = 1 / (fr.mp - fr.mm)
    dU = psc(padd(eta, sg, -1), dm)
    dw = padd(eta, dU, -fr.mp)
    w = padd(cst(w0), dw)
    U = padd(cst(U0), dU)
    Z = padd(cst(ZZ), padd(psc(dU, arb(1) / 5), psc(B, 1 / (5 * A2))))
    a = M(w, U)
    b = M(w, Z)
    E1 = padd(padd(padd(cst(3), w, -1), a, -1), b, 2)
    E2 = padd(padd(psc(w, 2), a), cst(-4))
    E3 = padd(padd(padd(w, a, 2), b, -(be + 2)), cst(-4))
    mu = padd(padd(padd(w, a), b, -(be + 2)), cst(-1))
    wd = M(w, E1)
    Ud = M(U, E2)
    H = padd(psc(M(Z, E3), 5 * A2), Ud, -A2)
    etd = padd(wd, Ud, fr.mp)
    sd = padd(wd, Ud, fr.mm)
    ed = psc(M(e, mu), -1)
    P = padd(padd(etd, M(pdf(Y, 0), ed), -1), M(pdf(Y, 1), sd), -1)
    R = padd(padd(H, M(pdf(g, 0), ed), -1), M(pdf(g, 1), sd), -1)
    R = padd(psc(B, 5 * A2), M(e, R))
    if Lam is not None:  # residual of Lam' = al - V + 2z, V=wU, z=wZ
        f = padd(padd(cst(al), a, -1), b, 2)
        return padd(padd(M(pdf(Lam, 0), ed), M(pdf(Lam, 1), sd)), f, -1)
    return P, R, sd, mu, w, Z, padd(U, Z, -2)
def lam_poly(fr, be, Y, g, d):
    al = fr.a0
    L = {}
    mu0 = 2 - be * (al - 2) / 2
    for it in range(120):
        tr = min(d, it + 1)
        big = 0.0
        res = block_field(al, fr, be, Y, g, False, tr, Lam=L)
        for k, v in res.items():
            if k != C0 and k[0] + k[1] <= tr:
                big = max(big, float(v.abs_upper()))
                L[k] = (L.get(k, Z0_) - v / (-k[0] * mu0 + k[1] * fr.Lm)).mid()
        if tr == d and big < 1e-30: break
    return L
def dsup(p, i, box, dual=False, main=None):
    """sup over the block of |d p/d var_i| (i=0..3), leaving out the linear monomial main;
    i=4: derivative in alpha of a dual polynomial"""
    if i == 4: return supp({k: v.d for k, v in p.items() if isinstance(v, Du)}, box)
    return supp(pdf({k: v for k, v in p.items() if k != main}, i), box)
def manifold(fr, be, d):
    al = fr.a0
    Y = {}
    g = {}
    mu0 = 2 - be * (al - 2) / 2
    old = ctx.prec
    ctx.prec = 200
    for it in range(120):
        tr = min(d, it // 2 + 1)
        big = 0.0
        P, R, *_ = block_field(al, fr, be, Y, g, False, tr)
        for k, v in P.items():
            if k != C0 and k[0] + k[1] <= tr:
                big = max(big, float(v.abs_upper()))
                Y[k] = (Y.get(k, Z0_) - v / (fr.Lp + k[0] * mu0 - k[1] * fr.Lm)).mid()
        for k, v in R.items():
            if k != C0 and k[0] + k[1] <= tr:
                big = max(big, float(v.abs_upper()))
                g[k] = (g.get(k, Z0_) - v / (5 * (3 - al))).mid()
        if tr == d and big < 1e-30: break
    ctx.prec = old
    for q in (Y, g):
        for k in list(q):
            if q[k].abs_upper() < arb(10) ** -40: del q[k]
    return Y, g

def end_coords(st, P, al, fr, be, Y, g):
    """ring elements eta^, B^, sig, e at the end of the shot"""
    w, U, B, S = st
    A1, A2, iA2, *_ = P
    e = inverse(S)
    U0 = scal(mul(sub(al, const(1)), iA2), 2)
    dw = sub(w, A2)
    dU = sub(U, U0)
    eta = add(dw, scal(dU, fr.mp))
    sg = add(dw, scal(dU, fr.mm))
    def ev(p):
        d = max([k[0] for k in p] + [0])
        d1 = max([k[1] for k in p] + [0])
        pe = [const(1)]
        ps = [const(1)]
        for _ in range(d): pe.append(mul(pe[-1], e))
        for _ in range(d1): ps.append(mul(ps[-1], sg))
        s = const(0)
        for k, v in p.items(): s = add(s, scal(mul(pe[k[0]], ps[k[1]]), v))
        return s
    return sub(eta, ev(Y)), sub(B, ev(g)), sg, e

def shoot(al, c, be, Send, K, target, x0=0.5, Kc=None, hs=None):
    st, P, pos = centre(al, c, be, x0, Kc or KC)
    s = arb(x0).log()
    nst = 0
    mins = [float(v) for v in pos]
    first = list(mins)
    used = []
    while (not (st[3].c[0] > Send)) if hs is None else nst < len(hs):
        st, h, ps = step(st, P, K, target, 0.2, None if hs is None else hs[nst])
        used.append(h)
        s = s + h
        nst += 1
        if nst > 120:
            raise Refused('orbit left before S reached %g: S %.3g w %.3g B %.3g' % (Send, float(st[3].c[0]),
                    float(st[0].c[0]), float(st[2].c[0])))
        mins = [min(m, float(v)) for m, v in zip(mins, ps)]
    return st, P, dict(steps=nst, hs=used, X=s.exp(), x_end=float(s.exp()), pos_centre=first, pos_min=mins)

def f3(x): return '%.3g' % float(x)
STAGES = ((8, 6, 2), (10, 6, 2), (13, 7, 2), (16, 8, 2), (19, 8, 2), (21, 8, 2))
KST, TAR, KC = 38, 125, 32
def newton(n):
    be = 1 - n
    # starting values only (n=0: digits printed in the public problem PC-90589; n=4: digits found with program 1);
    # the proof does not use them
    al, c = (arb('2.20637649'), 1 / (arb('428.87745') * (6 - arb('2.20637649')))) if n == 0 else (arb('2.18892642'),
            arb('5.0176141e-4'))
    setdeg(1)
    s1 = arb(10) ** -50
    for Send, d, its in STAGES:
        fr = Frame(al)
        Y, g = manifold(fr, be, d)
        for it in range(its):
            A = lin(al, s1, 0)
            Cc = lin(c, 0, s1)
            st, P, inf = shoot(A, Cc, be, Send, KST, TAR)
            y, b, sg, e = end_coords(st, P, A, fr, be, Y, g)
            i1, i2 = IDX[(1, 0)], IDX[(0, 1)]
            J = [[y.c[i1] / s1, y.c[i2] / s1], [b.c[i1] / s1, b.c[i2] / s1]]
            D = J[0][0] * J[1][1] - J[0][1] * J[1][0]
            da = (J[1][1] * y.c[0] - J[0][1] * b.c[0]) / D
            dc = (J[0][0] * b.c[0] - J[1][0] * y.c[0]) / D
            al = (al - da).mid()
            c = (c - dc).mid()
            print('S>%g d=%d it %d eta %s B %s sig %s e %s dal %s dc %s x_end %.1f steps %d' % (Send, d, it,
                    f3(y.c[0]), f3(b.c[0]), f3(sg.c[0]), f3(e.c[0]), f3(da), f3(dc), inf['x_end'], inf['steps']),
                    flush=True)
            if abs(float(da)) < 1e-60: break
    json.dump(dict(n=n, al=al.str(100, radius=False), c=c.str(100, radius=False), J=[[J[i][j].str(30,
            radius=False) for j in (0, 1)] for i in (0, 1)], Send=Send, d=d), open(os.path.join(HERE,
            'start_n%d.json' % n), 'w'))
    print('RESULT newton n=%d alpha %s c %s' % (n, al.str(25, radius=False), c.str(20, radius=False)))

def supp(p, box, skip=()):
    t = Z0_
    for k, v in p.items():
        if k in skip: continue
        q = v.abs_upper()
        for i in range(4):
            if k[i]: q = q * box[i] ** k[i]
        t = t + q
    return t.upper()

def proof(n, kind='none', D=4, rEta=None, ratio=arb(1) / 4):
    if rEta is None: rEta = arb(5) / 10 ** (9 if n == 0 else 8)  # size of the block, chosen by trial
    if kind == 'small_block': rEta = rEta / 10
    be = 1 - n
    dat = json.load(open(os.path.join(HERE, 'start_n%d.json' % n)))
    al0, c0 = arb(dat['al']).mid(), arb(dat['c']).mid()
    Send = dat['Send']
    d = dat['d']
    J = [[arb(v).mid() for v in r] for r in dat['J']]
    rB = rEta * ratio
    fr = Frame(al0)
    Y, g = manifold(fr, be, d)
    if kind == 'heat_sign':  # wrong sign of the heat flux: c<0
        setdeg(1)
        g3f = lambda t: ['%.3g' % float(v) for v in t]
        right = centre(const(al0), const(c0), be, 0.5, KC)[2]
        up = []
        low = centre(const(al0), const(-c0), be, 0.5, KC, up)[2]
        print(' centre, c>0: lower bounds of Z/tau, (U-2Z)/tau, S/tau, w:', g3f(right))
        print(' centre, c<0: lower bounds', g3f(low), 'upper bounds', g3f(up))
        arrived = True
        try: shoot(const(al0), const(-c0), be, Send, KST, TAR)
        except Refused as ex:
            arrived = False
            print(' shot refused:', ex)
        ok = all(v > 0 for v in low) and arrived
        # expected: the same code accepts c>0 at the centre, proves Z<0 and S<0 there for c<0, and the orbit does not arrive
        expected = all(v > 0 for v in right) and up[0] < 0 and up[2] < 0 and not arrived
        print('RESULT program2 control n=%d kind=heat_sign ok=%s expected_refusal=%s' % (n, ok, expected))
        return expected
    setdeg(1)  # centre the square (no rigour needed here)
    s1 = arb(10) ** -50
    good = False
    hs = None
    for it in range(6):
        st, P, inf = shoot(lin(al0, s1, 0), lin(c0, 0, s1), be, Send, KST, TAR, hs=hs)
        hs = inf['hs']
        y, b, sg, e = end_coords(st, P, lin(al0, s1, 0), fr, be, Y, g)
        J = [[(q.c[IDX[m]] / s1).mid() for m in ((1, 0), (0, 1))] for q in (y, b)]
        print(' centring %d eta^/rEta %s B^/rB %s J %s' % (it, f3(y.c[0] / rEta), f3(b.c[0] / rB),
                [[f3(v) for v in r] for r in J]), flush=True)
        if abs(float(y.c[0] / rEta)) < 0.02 and abs(float(b.c[0] / rB)) < 0.02:
            good = True
            proof.centred = True
            break
        D_ = J[0][0] * J[1][1] - J[0][1] * J[1][0]
        al0, c0 = ((al0 - (J[1][1] * y.c[0] - J[0][1] * b.c[0]) / D_).mid(),
                   (c0 - (J[0][0] * b.c[0] - J[1][0] * y.c[0]) / D_).mid())
    if kind.startswith('shift='):  # red control: move alpha, and c with it so that B^ stays small
        q = arb(kind[6:])
        al0 = (al0 + q).mid()
        c0 = (c0 - q * J[1][0] / J[1][1]).mid()
    D_ = J[0][0] * J[1][1] - J[0][1] * J[1][0]
    k1, k2 = rEta * arb('1.6'), rB * arb('1.6')
    # p1 moves along the curve B^=0 (alpha and c together), p2 moves c alone
    aa = [(J[1][1] * k1 / D_).mid(), Z0_]
    cc = [(-J[1][0] * k1 / D_).mid(), (k2 / J[1][1]).mid()]
    setdeg(D)
    extra = {}
    # bend the parameter square: c gets p1^2, p1^3, p1^4 terms that remove those terms of B^
    # (found on a square shrunk by 1e-20, no rigour)
    sc = arb(10) ** -20
    for rnd in range(D + 1):
        A = lin(al0, aa[0] * sc, aa[1] * sc)
        Cc = lin(c0, cc[0] * sc, cc[1] * sc, {m: v * sc ** m[0] for m, v in extra.items()})
        st, P, inf = shoot(A, Cc, be, Send, KST, TAR, hs=hs)
        y, b, sg, e = end_coords(st, P, A, fr, be, Y, g)
        cf = {j: (b.c[IDX[(j, 0)]] / sc ** j).mid() for j in range(2, D + 1)}
        print(' bending %d: pure p1 coefficients of B^/rB %s' % (rnd, [f3(v / rB) for v in cf.values()]), flush=True)
        if all(abs(float(v / rB)) < 1e-3 for v in cf.values()): break
        for j in cf: extra[(j, 0)] = (extra.get((j, 0), Z0_) - cf[j] / J[1][1]).mid()
    # red control: the same square moved by three half widths along the curve B^=0
    if kind == 'neighbour':
        m = 3
        cf = [c0, cc[0]] + [extra.get((j, 0), Z0_) for j in range(2, D + 1)]
        nw = [sum([cf[k] * math.comb(k, j) * m ** (k - j) for k in range(j, D + 1)], Z0_).mid() for j in range(D + 1)]
        al0 = (al0 + m * aa[0]).mid()
        c0 = nw[0]
        cc[0] = nw[1]
        extra = {(j, 0): nw[j] for j in range(2, D + 1)}
    # the rigorous shot
    A = lin(al0, aa[0], aa[1])
    Cc = lin(c0, cc[0], cc[1], extra)
    st, P, inf = shoot(A, Cc, be, Send, KST, TAR, hs=hs)
    y, b, sg, e = end_coords(st, P, A, fr, be, Y, g)
    show = lambda q: ' '.join('%s:%s' % (MON[k], f3(q.c[k])) for k in range(NM)) + ' rem %s' % f3(q.r)
    print(' eta^/rEta', show(scal(y, 1 / rEta)))
    print(' B^/rB   ', show(scal(b, 1 / rB)))
    def edge(q, i):  # lower bound of q on p_i=+1 and upper bound on p_i=-1
        k = IDX[(1, 0) if i == 0 else (0, 1)]
        o = Z0_
        for j in range(1, NM):
            if j != k: o = o + q.c[j].abs_upper()
        o = o + q.r
        return (q.c[0] + q.c[k] - o).lower(), (q.c[0] - q.c[k] + o).upper()
    e1, e2 = edge(y, 0), edge(b, 1)
    assert J[1][1] != 0
    cover = bool(e1[0] > rEta and e1[1] < -rEta and e2[0] > rB and e2[1] < -rB)
    alb, cb = rng(A), rng(Cc)
    print(' edges eta^/rEta %s %s  B^/rB %s %s  covering %s' % (f3(e1[0] / rEta), f3(e1[1] / rEta), f3(e2[0] / rB),
            f3(e2[1] / rB), cover))
    # block
    box = [(e.t * arb('1.001')).upper(), (sg.t * arb('1.3')).upper(), rEta, rB]
    pol = block_field(alb, fr, be, Y, g, True)
    zero_ok = all(pol[i].get(C0, Z0_).contains(0) and pol[i].get(C0,
            Z0_).abs_upper() < arb(10) ** -6 for i in range(3))
    Pp, Rr, sd, mu, w, Zp, UZ = pol
    m1, m2, m3 = (0, 0, 1, 0), (0, 0, 0, 1), (0, 1, 0, 0)
    for q in (Pp, Rr, sd): q.pop(C0, None)
    g1 = Pp[m1].lower() * rEta - supp(Pp, box, (m1,))
    g2 = Rr[m2].lower() * rB - supp(Rr, box, (m2,))
    g3 = -sd[m3].upper() * box[1] - supp(sd, box, (m3,))
    lows = [q[C0].lower() - supp(q, box, (C0,)) for q in (mu, w, Zp, UZ)]
    iso = bool(zero_ok and g1 > 0 and g2 > 0 and g3 > 0 and all(v > 0 for v in lows) and e.c[0] > 0)
    print(' block e0 %s sig0 %s rEta %s rB %s: isolating %s, margins eta %s B %s sig %s ; mu,w,Z,U-2Z >= %s'
            % (f3(box[0]), f3(box[1]), f3(rEta), f3(rB), iso, f3(g1 / rEta), f3(g2 / rB), f3(g3 / box[1]),
            [f3(v) for v in lows]))
    # convergence: nu=max(|eta^|/q1,|B^|/q2) against M=|sig|+Ke*e
    def lead(p, sk):
        t = [Z0_] * 4
        for k, v in p.items():
            if k == sk: continue
            i = next(j for j in range(4) if k[j])
            q = v.abs_upper()
            for j in range(4):
                ex = k[j] - (1 if j == i else 0)
                if ex: q = q * box[j] ** ex
            t[i] = t[i] + q
        return [v.upper() for v in t]
    l1, l2, l3 = lead(Pp, m1), lead(Rr, m2), lead(sd, m3)
    conv_ok = False
    rate = 0
    best = None
    for q1 in (1.0, 0.3, 0.1, 3.0, 10.0):
        for q2 in (0.1, 0.03, 0.3, 1.0):
            for Ke in (1.0, 3.0, 0.3, 10.0):
                tot = lambda t: t[0] / Ke + t[1] + t[2] * q1 + t[3] * q2
                c1 = Pp[m1].lower() * q1 - tot(l1)
                c2 = Rr[m2].lower() * q2 - tot(l2)
                cp = l3[2] * q1 + l3[3] * q2
                c3 = -sd[m3].upper() - l3[1] - cp
                c4 = lows[0] - l3[0] / Ke - cp
                if c1 > 0 and c2 > 0 and c3 > 0 and c4 > 0:
                    conv_ok = True
                    nr = min(float(c3), float(c4)) * 0.999
                    best, rate = ((q1, q2, Ke), nr) if nr > rate else (best, rate)
    # halo constant A = lim x^al R:  x^al R = w^2 U x^(al-2) u^2, u^be = S w/(c x^2)
    X = inf['X']
    W = rng(st[0])
    Ux = rng(st[1])
    Sx = rng(st[3])
    lnu2 = (Sx * W / (cb * X * X)).log() * 2 / be if kind != 'heat_sign' else arb(0)
    Lp = lam_poly(fr, be, Y, g, d)
    res = block_field(alb, fr, be, Y, g, True, None, Lam=Lp)
    z00 = res.pop(C0, Z0_)
    lr = lead(res, None)
    ee, ss = rng(e), rng(sg)
    lamX = Z0_
    for k, v in Lp.items(): lamX = lamX + v * ee ** k[0] * ss ** k[1]
    if conv_ok and best:
        q1, q2, Ke = best
        M0 = (ss.abs_upper() + Ke * ee.abs_upper())
        rt = arb(rate) * arb('0.999')
        tail_ = (lr[0] / Ke + lr[1]) * M0 / rt
        for t_, q_, r_ in ((lr[2], q1, rEta), (lr[3], q2, rB)):
            tail_ = tail_ + t_ * r_ * (((q_ * M0 / r_).log()).abs_upper() + 1) / rt
        A_ = (2 * W.log() + Ux.log() + (alb - 2) * X.log() + lnu2 - lamX + arb(0, tail_.upper())).exp()
        print(' halo constant A in [%s, %s] (consistency of the zero term: %s)' % (A_.lower().str(14, radius=False),
                A_.upper().str(14, radius=False), z00.contains(0)))
    # uniqueness on the half square |p|<=1/2 among orbits that stay in the block (all norms hold for complex |p|<=1, so the
    # remainder functions are analytic there and Cauchy bounds their derivatives on the half square by 2 r)
    def dp(q, i):
        m = IDX[(1, 0) if i == 0 else (0, 1)]
        o = 2 * q.r + 2 * q.n[DEG + 1]
        for j in range(NM):
            if j != m and MON[j][i]: o = o + MON[j][i] * q.c[j].abs_upper() / arb(2) ** (DG[j] - 1)
        return q.c[m] + arb(0, o.upper())
    Dm = [[dp(q, i) for i in (0, 1)] for q in (y, b, sg, e, A)]
    k0 = min(((Dm[0][0].abs_lower() - Dm[0][1].abs_upper()) / rEta).lower(),
            ((Dm[1][1].abs_lower() - Dm[1][0].abs_upper()) / rB).lower())
    uni = False
    if k0 > 0 and iso:
        S2 = lambda r: r[0].abs_upper() + r[1].abs_upper()
        ks0, kq0, k1a = S2(Dm[2]) / k0, S2(Dm[3]) / rng(e).abs_lower() / k0, S2(Dm[4]) / k0
        dual = block_field(Du(alb, 1), fr, be, Y, g, True)
        e0 = box[0]
        for fs in (1.0, 3.0, 10.0, 100.0):
            for fq in (1.0, 10.0, 100.0, 1000.0):
                ks, kq = ks0 * fs + rEta * fs / 10, kq0 * fq + rEta * fq / 10
                ot = lambda p, dpol: (dsup(p, 1, box) * ks + dsup(p, 0, box) * e0 * kq + dsup(dpol, 4, box) * k1a)
                ge = (Pp[m1].lower() - dsup(Pp, 2, box, main=m1)) * rEta - dsup(Pp, 3, box) * rB - ot(Pp, dual[0])
                gb = (Rr[m2].lower() - dsup(Rr, 3, box, main=m2)) * rB - dsup(Rr, 2, box) * rEta - ot(Rr,
                        dual[1]) - supp(Rr, box) * kq
                gs = (-sd[m3].upper() - dsup(sd, 1, box, main=m3)) * ks - dsup(sd, 2, box) * rEta - dsup(sd, 3,
                        box) * rB - dsup(sd, 0, box) * e0 * kq - dsup(dual[2], 4, box) * k1a
                rat = min((ge / rEta).lower(), (gb / rB / e0).lower())
                dmu = dsup(mu, 2, box) * rEta + dsup(mu, 3, box) * rB + ot(mu, dual[3])
                if not uni and ge > 0 and gb > 0 and gs > 0 and rat * kq > dmu:
                    uni = True
                    print(' uniqueness in the half square True: growth rate of a difference %s, ks %s kq %s k1 %s'
                            % (f3(rat), f3(ks), f3(kq), f3(k1a)))
    if not uni: print(' uniqueness in the half square False')
    pos_ok = all(v > 0 for v in inf['pos_min'])
    # a control is refused for the expected reason only if the test that it aims at fails and every other test passes
    others = bool(good and conv_ok and pos_ok and zero_ok and z00.contains(0) and all(v > 0 for v in lows) and e.c[0] > 0)
    expected = False
    if kind == 'neighbour':  # every orbit of the square is outside the block, on the side eta^ > rEta
        ylow = rng(y).lower()
        expected = bool(others and iso and uni and not cover and ylow > rEta and e2[0] > rB and e2[1] < -rB)
        print(' all orbits of the square have eta^/rEta >=', f3(ylow / rEta))
    if kind == 'small_block':  # the field does not point outwards on the face |B^|=rB
        expected = bool(others and cover and not iso and g1 > 0 and g2 < 0 and g3 > 0)
    ok = cover and iso and conv_ok and pos_ok and z00.contains(0)
    print(' convergence %s, decay rate of |sig|+K e at least %.3f' % (conv_ok, rate))
    print(' positivity of Z, U-2Z, S, w: centre %s all steps %s %s'
          % (['%.3g' % v for v in inf['pos_centre']], ['%.3g' % v for v in inf['pos_min']], pos_ok))
    print('RESULT program2 %s n=%d kind=%s ok=%s%s unique=%s alpha [%s, %s] c [%s, %s] x_end %.1f steps %d'
            % ('proof' if kind == 'none' else 'control', n, kind, ok, '' if kind == 'none' else ' expected_refusal=%s' % expected, uni, alb.lower().str(20, radius=False),
            alb.upper().str(20, radius=False), cb.lower().str(17, radius=False), cb.upper().str(17, radius=False),
            inf['x_end'], inf['steps']), flush=True)
    return bool(ok and uni) if kind == 'none' else expected

def main(argv):
    """returns the exit status: 0 = proof complete, or control refused for the expected reason"""
    what, n = argv[0], int(argv[1])
    print('START program2', *argv, flush=True)
    if what == 'newton':
        newton(n)
        return 0
    if what == 'proof': return 0 if proof(n) else 4
    kind = argv[2]
    if what != 'control' or not (kind in ('heat_sign', 'neighbour', 'small_block') or kind.startswith('shift=')):
        raise ValueError('unknown mode or control')
    proof.centred = False
    try: res = proof(n, kind)
    except Refused as ex:  # only this exception is a refusal; every other one ends the program without a RESULT line
        res = kind.startswith('shift=') and proof.centred  # the same code reached the end of the unshifted orbit before
        print('RESULT program2 control n=%d kind=%s ok=False expected_refusal=%s (stopped: %s)' % (n, kind, res, ex))
    return 0 if res else 5

if __name__ == '__main__': sys.exit(main(sys.argv[1:]))
