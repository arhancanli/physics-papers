# Program 2 for the whole family 0 <= n <= 4 of heat laws.  One shot, a covering argument and a cone argument, with the exponent n as a
# third parameter: n = n_j + HW*t/TAU, |t| <= 1, and the piece j is the set |t| <= TAU.  Variables, field and series: see collapse_ball.py.
# New here: every number is a polynomial in (p1,p2,t), p1 and p2 count with weight 2 and 3, t with weight 1, total weight <= D, plus a ball.
#     be = 1-n,   al = A(t) + aa*p1,   c = C(t,p1) + cc*p2,
# where A and C are polynomials read from the start file (found without rigour by `start`; the proof does not use how they were found).
# The end block has the coordinates eps = 1/S, sigma, eta^ = eta - Y, B^ = B - g; Y and g are polynomials in (eps,sigma) whose coefficients
# are affine functions of al and n on each piece.  The linear forms sigma, eta and the size of the block are the same for all pieces.
#
# usage: collapse_family.py start file            writes the start file (no rigour, about half an hour)
#        collapse_family.py piece file j [j2]     proof for the pieces j..j2: one line PIECE each
#        collapse_family.py control file j kind   kind = heat_sign (heat flows inwards), neighbour (square moved by three half widths), shift=1e-9
#                                                 or shift=0.001 (exponent n+shift with the parameters of n), small_block:
#                                                 must end with ok=False expected_refusal=True, exit status 0
#        collapse_family.py glue file out logs... joins the pieces: one continuous branch, range and slope of al(n); table in the file out
import sys, os, math, json
from flint import arb, ctx
import collapse_ball as cb
from collapse_ball import T, Refused, Z0_, C0, add, sub, scal, mul, conv, const, rng, fold, inverse, supp, pdf, padd, pmul, psc, var
PREC = 160
NP = 100                       # number of pieces
TAU = arb(4) / 5
HW = arb(2) / NP               # half width of a piece in n
D = 8                          # weight of the polynomials
WT = (2, 3, 1)                 # weights of p1, p2, t
KST, TAR, KC, HMAX, X0 = 24, 74, 26, 0.25, 0.5
SEND = 10
REta, RB = arb(1) / 25000, arb(1) / 50000
E0, SIG0 = arb('0.1035'), arb('0.0235')
DB = 8                         # degree of Y and g
KP1, KP2 = arb(8) / 5, 3      # eta^ and B^ run over about [-KP1,KP1] and [-KP2,KP2] times the size of the block
FR = cb.Frame(arb('2.1975'))   # linear forms sigma, eta for all pieces

def node(j): return arb(4 * j + 2) / NP
def end(j): return 5820923 - 3667 * j  # end of the shot of piece j: ln(x/X0)*2^20.  It moves slowly with j, so that neighbouring pieces can be joined
def setdeg(D_):
    """ring of collapse_ball with monomials p1^i p2^j t^k of weight <= D_, and four error symbols"""
    M = [(i, j, k, 0) for i in range(D_ + 1) for j in range(D_ + 1) for k in range(D_ + 1) if WT[0] * i + WT[1] * j + WT[2] * k <= D_]
    wt = lambda m: WT[0] * m[0] + WT[1] * m[1] + WT[2] * m[2]
    M.sort(key=lambda m: (wt(m), m))
    cb.DEG = D_
    cb.MON = M + [(0, 0, 0, l) for l in (1, 2, 3, 4)]
    cb.IDX = {m[:3]: k for k, m in enumerate(M)}
    cb.NM = len(cb.MON)
    cb.QI = list(range(cb.NM - 4, cb.NM))
    cb.DG = [D_ + 1 if m[3] else wt(m) for m in cb.MON]
    where = {m: k for k, m in enumerate(cb.MON)}
    cb.PAIRS = [[] for _ in cb.MON]
    bad = set()
    for i, a in enumerate(cb.MON):
        for j, b in enumerate(cb.MON):
            m = tuple(x + y for x, y in zip(a, b))
            if m in where and not (a[3] and b[3]): cb.PAIRS[where[m]].append((i, j))
            else: bad.add((cb.DG[i], cb.DG[j]))
    cb.BAD = sorted(bad)
def ring(co):
    """ring element from {(i,j,k): number}"""
    c = [Z0_] * cb.NM
    for m, v in co.items():
        if m in cb.IDX: c[cb.IDX[m]] = arb(v)
    return T(c)

# ---------- the shot (as in collapse_ball, but be is a ring element) ----------
def centre(al, c, be2, x0, K, upper=None):
    """regular solution, series in tau=(x/x0)^2; be2 = be+2.  Returns (w,U,B,S) at x0 and the positivity facts on (0,x0]"""
    A1 = scal(sub(const(6), al), 0.5)
    A2 = sub(const(3), al)
    iA2 = inverse(A2)
    TT = arb(x0) ** 2
    zero = const(0)
    w, U, Z, S, a, b, bb, B = [const(3)], [zero], [zero], [zero], [zero], [zero], [zero], [A1]
    for k in range(1, K + 1):
        for L in (w, U, Z, S): L.append(zero)
        if k == 1:
            U[1] = const(TT / 9)
            S[1] = scal(c, TT / 3)
        else:
            E2 = [sub(add(scal(w[j], 2), a[j]), const(4 if j == 0 else 0)) for j in range(k)] + [zero]
            E4 = [sub(sub(add(w[j], a[j]), bb[j]), const(1 if j == 0 else 0)) for j in range(k)] + [zero]
            U[k] = scal(conv(U, E2, k), arb(1) / (2 * k - 2))
            S[k] = scal(conv(S, E4, k), arb(1) / (2 * k - 2))
        E3 = [sub(sub(add(w[j], scal(a[j], 2)), bb[j]), const(4 if j == 0 else 0)) for j in range(k)] + [zero]
        B.append(zero)
        Z[k] = scal(add(conv(Z, E3, k), conv(S, B, k)), arb(1) / (2 * k + 1))  # S0=0, so B_k is not needed
        B[k] = scal(mul(A2, sub(U[k], scal(Z[k], 5))), -1)
        a.append(conv(w, U, k))
        b.append(conv(w, Z, k))
        bb.append(mul(b[k], be2))
        E1 = [add(sub(const(3 if j == 0 else 0), add(w[j], a[j])), scal(b[j], 2)) for j in range(k + 1)]
        w[k] = scal(conv(w, E1, k), arb(1) / (2 * k + 3))
    rho = cb.tail([w, U, Z, S], (A1, A2, iA2, be2.t - 2, True), K, arb(1) / (2 * K + 2), K + 1)
    st = []
    for L, r in zip((w, U, Z, S), rho):
        s = zero
        for x in L: s = add(s, x)
        st.append(T(s.c, (s.r + r).upper()))
    def low(L, r, k0):
        t = rng(L[k0])
        q = Z0_
        for x in L[k0 + 1:]: q = q + x.t
        if upper is not None: upper.append((t + q + r).upper())
        return (t - q - r).lower()
    UZ = [sub(u, scal(z, 2)) for u, z in zip(U, Z)]
    pos = [low(Z, rho[2], 1), low(UZ, rho[1] + 2 * rho[2], 1), low(S, rho[3], 1), low(w, rho[0], 0)]
    B_ = sub(A1, mul(A2, sub(st[1], scal(st[2], 5))))
    return fold([st[0], st[1], B_, st[3]]), (A1, A2, iA2, be2), pos

def step(st, P, K, target, hmax, hfix=None, left=None):
    A1, A2, iA2, be2 = P
    w, U, B, S = [[x] for x in st]
    a, b, Z, E1, E2, E3, E4 = [], [], [], [], [], [], []
    zero = const(0)
    A1i = mul(A1, iA2)
    for k in range(K):
        z = add(U[k], mul(B[k], iA2))
        if k == 0: z = sub(z, A1i)
        Z.append(scal(z, arb(1) / 5))
        a.append(conv(w, U, k))
        b.append(conv(w, Z, k))
        wa = add(w[k], a[k])
        bb = mul(b[k], be2)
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
    if hfix is None:
        h = hmax
        for k in (K - 1, K):
            m = max(float(x[k].t.log()) for x in (w, U, B, S))
            h = min(h, math.exp((-target * math.log(2) - m) / k))
        h = arb(round(h * 2 ** 20) if left is None else min(round(h * 2 ** 20), left)) / 2 ** 20
    else: h = hfix
    pw = arb(1)
    co = [[], [], [], []]
    for k in range(K + 1):
        for L, x in zip(co, (w, U, B, S)): L.append(scal(x[k], pw))
        pw = pw * h
    rho = cb.tail(co, (A1, A2, iA2, be2.t - 2, False), K, h / (K + 1), K)
    out = []
    for L, r in zip(co, rho):
        s = zero
        for x in L: s = add(s, x)
        out.append(T(s.c, (s.r + r).upper()))
    def rg(L, r):
        q = Z0_
        for x in L[1:]: q = q + x.t
        return (rng(L[0]) - q - r).lower()
    Zc = [scal(sub(add(u, mul(b_, iA2)), A1i if i == 0 else zero), arb(1) / 5) for i, (u, b_) in enumerate(zip(co[1], co[2]))]
    rz = (rho[1] + rho[2] * iA2.t) / 5
    UZ = [sub(u, scal(z, 2)) for u, z in zip(co[1], Zc)]
    pos = [rg(Zc, rz), rg(UZ, rho[1] + 2 * rz), rg(co[3], rho[3]), rg(co[0], rho[0])]
    return fold(out), h, pos

def shoot(al, c, be2, hs=None, Send=SEND, end=None):
    """steps hs, if given; otherwise steps are chosen until ln(x/X0) = end/2^20, or until S > Send if no end is given"""
    st, P, pos = centre(al, c, be2, X0, KC)
    mins = [float(v) for v in pos]
    used = []
    left = end
    while len(used) < len(hs) if hs is not None else left > 0 if end is not None else not (st[3].c[0] > Send):
        st, h, ps = step(st, P, KST, TAR, HMAX, None if hs is None else hs[len(used)], left)
        if left is not None: left -= round(float(h * 2 ** 20))
        used.append(h)
        if len(used) > 80: raise Refused('orbit left before S reached %g: S %.3g w %.3g B %.3g'
                                         % (Send, float(st[3].c[0]), float(st[0].c[0]), float(st[2].c[0])))
        mins = [min(m, float(v)) for m, v in zip(mins, ps)]
    return st, P, used, mins

# ---------- the end block, with coefficients that depend on al and n ----------
class D2(cb.Du):
    """number with its derivatives in al and in n (three balls)"""
    __slots__ = ('v', 'd', 'n')
    def __init__(s, v, d=0, n=0): s.v, s.d, s.n = arb(v), arb(d), arb(n)
    @staticmethod
    def up(o): return o if isinstance(o, D2) else D2(o)
    def __add__(s, o):
        o = D2.up(o)
        return D2(s.v + o.v, s.d + o.d, s.n + o.n)
    __radd__ = __add__
    def __neg__(s): return D2(-s.v, -s.d, -s.n)
    def __sub__(s, o): return s + (-D2.up(o))
    def __rsub__(s, o): return D2.up(o) + (-s)
    def __mul__(s, o):
        o = D2.up(o)
        return D2(s.v * o.v, s.d * o.v + s.v * o.d, s.n * o.v + s.v * o.n)
    __rmul__ = __mul__
    def inv(s):
        i = 1 / s.v
        return D2(i, -s.d * i * i, -s.n * i * i)
    def __truediv__(s, o): return s * D2.up(o).inv()
    def __rtruediv__(s, o): return D2.up(o) * s.inv()
def frame(al):
    f = cb.Frame(al)
    f.mp, f.mm = FR.mp, FR.mm
    return f
def surfaces(al0, n0):
    """Y, g at (al0,n0) and numbers for their derivatives in al and n (no rigour; any numbers are allowed): {monomial: (v, d_al, d_n)}"""
    h = arb(2) ** -40
    f = lambda a, n: cb.manifold(frame(a), 1 - n, DB)
    m0 = f(al0, n0)
    ma, mb, mc, md = f(al0 + h, n0), f(al0 - h, n0), f(al0, n0 + h), f(al0, n0 - h)
    out = []
    for i in (0, 1):
        o = {}
        for k in m0[i]:
            g = lambda m: m[i].get(k, Z0_)
            o[k] = tuple(arb(v.mid().str(30, radius=False)).mid() for v in (m0[i][k], (g(ma) - g(mb)) / (2 * h), (g(mc) - g(md)) / (2 * h)))
        out.append(o)
    return out
def block(Ys, gs, al0, n0, da, dn, sizes=None):
    """field of the block as polynomials for |al-al0|<=da, |n-n0|<=dn.  Three lists: enclosure of the coefficients, of their derivatives in al, in n"""
    lift = lambda p, a, n: {k: D2(v[0] + a * v[1] + n * v[2], v[1], v[2]) for k, v in p.items()}
    fr = frame(al0)
    A_, N_ = arb(0, da.upper()), arb(0, dn.upper())
    mid = cb.block_field(D2(al0, 1, 0), fr, D2(1 - n0, 0, -1), lift(Ys, Z0_, Z0_), lift(gs, Z0_, Z0_), True)
    bal = cb.block_field(D2(al0 + A_, 1, 0), fr, D2(1 - n0 + N_, 0, -1), lift(Ys, A_, N_), lift(gs, A_, N_), True)
    val, dal, dnn = [], [], []
    for p, q in zip(mid, bal):
        g = {k: D2.up(v) for k, v in q.items()}
        dal.append({k: v.d for k, v in g.items()})
        dnn.append({k: v.n for k, v in g.items()})
        val.append({k: D2.up(p[k]).v + (A_ * g[k].d + N_ * g[k].n if k != C0 or len(val) > 2 else 0) for k in g})  # mean value theorem in (al,n)
        # the constant terms of eta^', eps*B^', sigma' vanish for all al, n (fixed point); prove() checks this at the midpoint and that 0 is
        # in the enclosures of their derivatives, and then drops them
    return val, dal, dnn
def end_coords(st, P, al, dn_, fams, al0):
    """ring elements eta^, B^, sigma, eps at the end of the shot; dn_ = n - n_j as ring element"""
    w, U, B, S = st
    A1, A2, iA2, _ = P
    e = inverse(S)
    U0 = scal(mul(sub(al, const(1)), iA2), 2)
    dw, dU = sub(w, A2), sub(U, U0)
    eta, sg = add(dw, scal(dU, FR.mp)), add(dw, scal(dU, FR.mm))
    da = sub(al, const(al0))
    pe, ps = [const(1)], [const(1)]
    for _ in range(DB):
        pe.append(mul(pe[-1], e))
        ps.append(mul(ps[-1], sg))
    def ev(p):
        s = [const(0)] * 3
        for k, v in p.items():
            q = mul(pe[k[0]], ps[k[1]])
            s = [add(x, scal(q, y)) for x, y in zip(s, v)]
        return add(s[0], add(mul(s[1], da), mul(s[2], dn_)))
    return sub(eta, ev(fams[0])), sub(B, ev(fams[1])), sg, e

# ---------- start values: Newton's method for power series in (t,p1), no rigour ----------
def wmul(a, b):
    r = {}
    for (i, k), v in a.items():
        for (l, m), x in b.items():
            if WT[0] * (i + l) + k + m <= D: r[(i + l, k + m)] = (r.get((i + l, k + m), Z0_) + v * x).mid()
    return r
def winv(a):
    i0 = 1 / a[(0, 0)]
    x = {k: -v * i0 for k, v in a.items() if k != (0, 0)}
    s = {(0, 0): arb(1)}
    p = dict(s)
    for _ in range(D):
        p = wmul(p, x)
        for k, v in p.items(): s[k] = s.get(k, Z0_) + v
    return {k: (v * i0).mid() for k, v in s.items()}
def wadd(a, b, q=1):
    r = dict(a)
    for k, v in b.items(): r[k] = (r.get(k, Z0_) + q * v).mid()
    return r
def params(A, C, aa, cc, n0, sc=1):
    """ring elements al, c, be+2, n-n0.  A: {k: v}, C: {(i,k): v}; sc: shrinks (t,p1,p2) by sc^weight"""
    s = lambda w: arb(sc) ** w
    al = ring({**{(0, 0, k): v * s(k) for k, v in A.items()}, (1, 0, 0): aa * s(WT[0])})
    c = ring({**{(i, 0, k): v * s(WT[0] * i + k) for (i, k), v in C.items()}, (0, 1, 0): cc * s(WT[1])})
    return al, c, ring({(0, 0, 0): 3 - n0, (0, 0, 1): -HW / TAU * s(1)}), ring({(0, 0, 1): HW / TAU * s(1)})
def refine(A, C, aa, cc, n0, fams, al0, xend, rounds, say):
    """Newton: after it eta^=0 on p1=p2=0 and B^=0 on p2=0, as power series in (t,p1)"""
    sc = arb(2) ** -60
    hs = None
    for it in range(rounds):
        al, c, be2, dn_ = params(A, C, aa, cc, n0, sc)
        st, P, hs, _ = shoot(al, c, be2, hs, end=xend)
        y, b, sg, e = end_coords(st, P, al, dn_, fams, al0)
        part = lambda q, j: {(i, k): (q.c[x] / sc ** (WT[0] * i + WT[1] * j + k)).mid() for (i, j_, k), x in cb.IDX.items() if j_ == j}
        y0, y2, b0, b2 = part(y, 0), part(y, 1), part(b, 0), part(b, 1)
        q = wmul(b0, winv(b2))                      # p2 along B^=0 (first order)
        y1 = wadd(y0, wmul(q, y2), -1)
        E = {(0, k): v for (i, k), v in y1.items() if i == 0}
        F = {(0, k): v for (i, k), v in y1.items() if i == 1}
        d = {k: -v for k, v in wmul(E, winv(F)).items()}  # shift of p1 as a series in t
        size = max([abs(float(v)) for v in d.values()]), max([abs(float(v)) for v in q.values()])
        C = wadd(C, {k: v * cc for k, v in q.items()}, -1)
        A = {k: (A.get(k, Z0_) + aa * d.get((0, k), Z0_)).mid() for k in range(D + 1)}
        new = {}                                    # C(t,p1) -> C(t,p1+d(t))
        sh = wadd({(1, 0): arb(1)}, d)
        for i in range(D // WT[0] + 1):
            pw = {(0, k): v for (i_, k), v in C.items() if i_ == i}
            for _ in range(i): pw = wmul(pw, sh)
            new = wadd(new, pw)
        C = new
        # scale: eta^ = KP1*REta*p1, B^ = KP2*RB*p2 to first order
        J = F[(0, 0)] / aa
        aan, ccn = (KP1 * REta / J).mid(), (KP2 * RB / (b2[(0, 0)] / cc)).mid()
        C = {k: (v * (aan / aa) ** k[0]).mid() for k, v in C.items()}
        aa, cc = aan, ccn
        say('   round %d: correction of p1 %.2g, of p2 %.2g; d eta^/d al %.4g  d B^/d c %.3g  steps %d' % (it, size[0], size[1], float(J), float(KP2 * RB / cc), len(hs)))
        if max(size) < 0.1: break                     # the convergence is quadratic
    return A, C, aa, cc, hs, max(size) < 0.1
def centre_newton(al, c, n0, say):
    """floating Newton for one n; returns al, c, J11 along the curve B^=0, J22"""
    setdeg(3)
    s1 = arb(2) ** -100
    for Send, it in [(S, i) for S in (3, 5, 8, SEND) for i in range(6)]:  # the end of the shot is moved out step by step
        if it and abs(float(da)) < 1e-20: continue
        if not it: fams = [{k: (v, Z0_, Z0_) for k, v in m.items()} for m in cb.manifold(frame(al), 1 - n0, DB)]
        al_ = al if not it else al_
        A = ring({(0, 0, 0): al, (1, 0, 0): s1})
        st, P, hs, _ = shoot(A, ring({(0, 0, 0): c, (0, 1, 0): s1}), const(3 - n0), None, Send)
        y, b, sg, e = end_coords(st, P, A, const(0), fams, al_)
        i1, i2 = cb.IDX[(1, 0, 0)], cb.IDX[(0, 1, 0)]
        J = [[q.c[i] / s1 for i in (i1, i2)] for q in (y, b)]
        dt = J[0][0] * J[1][1] - J[0][1] * J[1][0]
        da, dc = (J[1][1] * y.c[0] - J[0][1] * b.c[0]) / dt, (J[0][0] * b.c[0] - J[1][0] * y.c[0]) / dt
        al, c = (al - da).mid(), (c - dc).mid()
    say('  centre n=%s al %s c %s sigma %.4f eps %.4f correction %.1g' % (n0.str(6, radius=False), al.str(15, radius=False), c.str(12, radius=False), float(sg.c[0]), float(e.c[0]), float(da)))
    return al, c, (dt / J[1][1]).mid(), J[1][1].mid(), (-J[1][0] / J[1][1]).mid()
def make_start(fn, only=None):
    say = lambda t: print(t, flush=True)
    done = {}
    if os.path.exists(fn):
        for l in open(fn):
            o = json.loads(l)
            done[o['j']] = o
    dat = json.load(open(os.path.join(cb.HERE, 'start_n0.json')))
    al, c = arb(dat['al']).mid(), arb(dat['c']).mid()
    slope_a, slope_c = arb('-0.00566'), arb('-0.0000356')  # rough first step from n=0 to the first node
    ga, gc = al + slope_a * node(0), c + slope_c * node(0)
    tx = lambda v: v.str(45, radius=False)
    for j in range(NP):
        if j not in done:
            n0 = node(j)
            say('START piece %d' % j)
            if j in (0,) or j - 1 not in done:
                al0, c0, J1, J2, cs = centre_newton(ga.mid(), gc.mid(), n0, say)
                aa, cc = (KP1 * REta / J1).mid(), (KP2 * RB / J2).mid()
                A, C = {0: al0}, {(0, 0): c0, (1, 0): (cs * aa).mid()}
            else:  # continue the series of the piece before: t -> t + 2*TAU
                o = load(done[j - 1])
                x = 2 * TAU
                A = {k: sum([o['A'].get(m, Z0_) * math.comb(m, k) * x ** (m - k) for m in range(k, D + 1)], Z0_).mid() for k in range(D + 1)}
                C = {(i, k): sum([o['C'].get((i, m), Z0_) * math.comb(m, k) * x ** (m - k) for m in range(k, D + 1 - WT[0] * i)], Z0_).mid()
                     for i in range(D // WT[0] + 1) for k in range(D + 1 - WT[0] * i)}
                aa, cc = o['aa'], o['cc']
            setdeg(D)
            al0 = arb(tx(A[0])).mid()
            fams = surfaces(al0, n0)
            A, C, aa, cc, hs, good = refine(A, C, aa, cc, n0, fams, al0, end(j), 7, say)
            if not good: raise SystemExit('no start values for piece %d' % j)
            o = dict(j=j, al0=tx(al0), aa=tx(aa), cc=tx(cc), A=[tx(A.get(k, Z0_)) for k in range(D + 1)],
                     C=[[i, k, tx(v)] for (i, k), v in sorted(C.items())], hs=[int(float(h * 2 ** 20)) for h in hs],
                     Y=[[*k, *[x.str(30, radius=False) for x in v]] for k, v in sorted(fams[0].items())],
                     g=[[*k, *[x.str(30, radius=False) for x in v]] for k, v in sorted(fams[1].items())])
            with open(fn, 'a') as f: f.write(json.dumps(o) + '\n')
            done[j] = o
        if only is not None and j >= only: break
    print('RESULT start pieces %d of %d' % (len(done), NP))
def load(o):
    m = lambda s: arb(s).mid()
    return dict(j=o['j'], al0=m(o['al0']), aa=m(o['aa']), cc=m(o['cc']), A={k: m(v) for k, v in enumerate(o['A'])},
                C={(i, k): m(v) for i, k, v in o['C']}, hs=[arb(h) / 2 ** 20 for h in o['hs']],
                Y={(q[0], q[1], q[2], q[3]): tuple(m(x) for x in q[4:]) for q in o['Y']},
                g={(q[0], q[1], q[2], q[3]): tuple(m(x) for x in q[4:]) for q in o['g']})
def read_start(fn): return {o['j']: load(o) for o in map(json.loads, open(fn))}

# ---------- proof for one piece ----------
def hi(x, k=15):
    u = x.upper()
    s = (u + abs(u) * arb(10) ** (1 - k)).str(k, radius=False)
    assert arb(s) >= u
    return s
def lo(x, k=15): return (lambda s: s[1:] if s[0] == '-' else '-' + s)(hi(-x, k))
f3 = lambda x: '%.3g' % float(x)
def lead(p, box, sk):
    """|p - (monomial sk)| <= sum_i t_i |variable i| on the block"""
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
def partial(q, i):
    """enclosure of the derivative of a ring element in p1, p2 or t (i=0,1,2) for |p1|,|p2|<=1/2, |t|<=TAU.
    The rest (remainder and error symbols) is analytic and bounded for |p1|,|p2|,|t|<1: Cauchy's estimate"""
    dist = 1 - TAU if i == 2 else arb(1) / 2
    v = Z0_
    o = (q.r + q.n[cb.DEG + 1]) / dist
    for m, x in cb.IDX.items():
        if not m[i]: continue
        e = list(m)
        e[i] -= 1
        z = m[i] * q.c[x]
        if e == [0, 0, 0]: v = z
        else: o = o + z.abs_upper() / arb(2) ** (e[0] + e[1]) * TAU ** e[2]
    return v + arb(0, o.upper())
def prove(o, kind='none'):
    j, n0, al0 = o['j'], node(o['j']), o['al0']
    A, C, aa, cc, hs = dict(o['A']), dict(o['C']), o['aa'], o['cc'], o['hs']
    rE, rB = REta, RB
    if kind == 'small_block': rE, rB = rE / 10, rB / 1000
    if kind == 'heat_sign':  # wrong sign of the heat flux
        setdeg(1)
        be2 = const(3 - n0)
        up = []
        right = centre(const(A[0]), const(C[(0, 0)]), be2, X0, KC)[2]
        low = centre(const(A[0]), const(-C[(0, 0)]), be2, X0, KC, up)[2]
        print(' centre, c>0: lower bounds of Z/tau, (U-2Z)/tau, S/tau, w:', [f3(v) for v in right])
        print(' centre, c<0: upper bounds', [f3(v) for v in up])
        arrived = True
        try: shoot(const(A[0]), const(-C[(0, 0)]), be2)
        except Refused as ex:
            arrived = False
            print(' shot refused:', ex)
        return dict(ok=all(v > 0 for v in low) and arrived, expected=bool(all(v > 0 for v in right) and up[0] < 0 and up[2] < 0 and not arrived))
    if kind == 'neighbour':  # the same square moved by three half widths along the curve B^=0
        new = {}
        for i in range(D // WT[0] + 1):
            pw = {(0, k): v for (i_, k), v in C.items() if i_ == i}
            for _ in range(i): pw = wmul(pw, {(1, 0): arb(1), (0, 0): arb(3)})
            new = wadd(new, pw)
        C = new
        A[0] = (A[0] + 3 * aa).mid()
    setdeg(D)
    al, c, be2, dn_ = params(A, C, aa, cc, n0)
    if kind.startswith('shift='):  # the parameters (A,C) of this piece with the exponent n+q
        q = arb(kind[6:])
        prove.unshifted = shoot(al, c, be2, hs)[0][3].c[0] > SEND - 1  # first the right exponent: the orbit arrives
        be2, dn_ = sub(be2, const(q)), add(dn_, const(q))
    st, P, hs, mins = shoot(al, c, be2, hs)
    y, b, sg, e = end_coords(st, P, al, dn_, (o['Y'], o['g']), al0)
    I = cb.IDX
    show = lambda q: 'const %s p1 %s p2 %s t %s ' % tuple(f3(q.c[I[m]]) for m in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))) + 'others %s errors %s' % (
        f3(sum([q.c[k].abs_upper() for m, k in I.items() if sum(m) > 1], Z0_)), f3(q.r + q.n[cb.DEG + 1]))
    print(' eta^/rEta', show(scal(y, 1 / rE)))
    print(' B^/rB    ', show(scal(b, 1 / rB)), ' steps', len(hs))
    def edge(q, m):  # lower bound on p=+1, upper bound on p=-1, for all values of the other parameters
        k = I[m]
        r = q.r
        for x in range(1, cb.NM):
            if x != k: r = r + q.c[x].abs_upper()
        return (q.c[0] + q.c[k] - r).lower(), (q.c[0] - q.c[k] + r).upper(), (q.c[0].abs_upper() + r).upper(), q.c[k].abs_lower()
    e1, e2 = edge(y, (1, 0, 0)), edge(b, (0, 1, 0))
    cover = bool(e1[0] > rE and e1[1] < -rE and e2[0] > rB and e2[1] < -rB and e.t < E0 and sg.t < SIG0 and e.c[0] > 0)
    print(' edges eta^/rEta %s %s  B^/rB %s %s  eps<=%s |sigma|<=%s covering %s' % (f3(e1[0] / rE), f3(e1[1] / rE), f3(e2[0] / rB), f3(e2[1] / rB), f3(e.t), f3(sg.t), cover))
    # block
    box = [E0, SIG0, rE, rB]
    da = sub(al, const(al0)).t
    dn = dn_.t
    val, dal, dnn = block(o['Y'], o['g'], al0, n0, da, dn)
    zero_ok = all(q.get(C0, Z0_).contains(0) and q.get(C0, Z0_).abs_upper() < lim for L, lim in ((val, arb(10) ** -30), (dal, arb(0.1)), (dnn, arb(0.1))) for q in L[:3])
    for L in (val, dal, dnn):
        for q in L[:3]: q.pop(C0, None)  # the origin is the fixed point for all al, n: these terms are zero
    Pp, Rr, sd, mu, w, Zp, UZ = val
    m1, m2, m3 = (0, 0, 1, 0), (0, 0, 0, 1), (0, 1, 0, 0)
    th1 = (supp(Pp, box, (m1,)) / (Pp[m1].lower() * rE)).upper()  # an orbit that stays has |eta^|<=th1*rE, |B^|<=th2*rB
    th2 = (supp(Rr, box, (m2,)) / (Rr[m2].lower() * rB)).upper()
    g3 = -sd[m3].upper() * box[1] - supp(sd, box, (m3,))
    lows = [q[C0].lower() - supp(q, box, (C0,)) for q in (mu, w, Zp, UZ)]
    iso = bool(zero_ok and Pp[m1].lower() > 0 and Rr[m2].lower() > 0 and th1 < 1 and th2 < 1 and g3 > 0 and all(v > 0 for v in lows))
    print(' block: isolating %s, theta eta %s B %s, sigma %s; mu,w,Z,U-2Z >= %s; |al-al0|<=%s |n-n0|<=%s' % (iso, f3(th1), f3(th2), f3(g3 / box[1]), [f3(v) for v in lows], f3(da), f3(dn)))
    l1, l2, l3 = lead(Pp, box, m1), lead(Rr, box, m2), lead(sd, box, m3)
    rate = 0.0
    for q1 in (1.0, 0.3, 0.1, 3.0, 10.0):
        for q2 in (0.1, 0.03, 0.3, 1.0):
            for Ke in (1.0, 3.0, 0.3, 10.0):
                tot = lambda t: t[0] / Ke + t[1] + t[2] * q1 + t[3] * q2
                cp = l3[2] * q1 + l3[3] * q2
                c3, c4 = -sd[m3].upper() - l3[1] - cp, lows[0] - l3[0] / Ke - cp
                if Pp[m1].lower() * q1 > tot(l1) and Rr[m2].lower() * q2 > tot(l2) and c3 > 0 and c4 > 0: rate = max(rate, min(float(c3), float(c4)) * 0.999)
    # where the solutions are in the square
    P1 = ((th1 * rE + e1[2]) / e1[3]).upper()
    P2 = ((th2 * rB + e2[2]) / e2[3]).upper()
    inner = bool(P1 < 0.5 and P2 < 0.5)
    # cones: two solutions (t,p), (t',p') with |t-t'| <= kap*max|p-p'| are equal
    G = [[partial(q, i) for i in (0, 1, 2)] for q in (y, b, sg, e, al)]
    ab = lambda x: x.abs_upper()
    kappa = None
    slope = None
    if iso and cover and inner:
        ein = rng(e).abs_lower()
        ds = lambda p, i, main=None: cb.dsup(p, i, box, main=main)
        tab = {}
        for name, i in (('P', 0), ('R', 1), ('s', 2), ('m', 3)):
            tab[name] = [ds(val[i], v, {'P': m1, 'R': m2, 's': m3}.get(name) if v == {'P': 2, 'R': 3, 's': 1}.get(name) else None) for v in range(4)] + [supp(dal[i], box), supp(dnn[i], box)]
        def cones(kap):
            k0 = min(((G[0][0].abs_lower() - ab(G[0][1]) - ab(G[0][2]) * kap) / rE).lower(), ((G[1][1].abs_lower() - ab(G[1][0]) - ab(G[1][2]) * kap) / rB).lower())
            if not k0 > 0: return None
            to = lambda r: ab(r[0]) + ab(r[1]) + ab(r[2]) * kap
            ks0, kq0, ka, kn = to(G[2]) / k0, to(G[3]) / ein / k0, to(G[4]) / k0, HW / TAU * kap / k0
            for fs in (1.0, 3.0, 10.0):
                for fq in (1.0, 3.0, 10.0, 30.0, 100.0):
                    ks, kq = ks0 * fs + rE * fs / 10, kq0 * fq + rE * fq / 10
                    ot = lambda t: t[1] * ks + t[0] * E0 * kq + t[4] * ka + t[5] * kn
                    ge = (Pp[m1].lower() - tab['P'][2]) * rE - tab['P'][3] * rB - ot(tab['P'])
                    gb = (Rr[m2].lower() - tab['R'][3]) * rB - tab['R'][2] * rE - ot(tab['R']) - supp(Rr, box) * kq
                    gs = (-sd[m3].upper() - tab['s'][1]) * ks - tab['s'][2] * rE - tab['s'][3] * rB - tab['s'][0] * E0 * kq - tab['s'][4] * ka - tab['s'][5] * kn
                    rat = min((ge / rE).lower(), (gb / rB / E0).lower())
                    if ge > 0 and gb > 0 and gs > 0 and rat * kq > tab['m'][2] * rE + tab['m'][3] * rB + ot(tab['m']): return float(rat)
            return None
        for kap in (0.0, 0.25, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0, 8.0, 12.0, 16.0, 24.0, 32.0, 48.0, 64.0):
            r = cones(arb(kap))
            if r is None: break
            kappa = (kap, r)
    uni = kappa is not None
    Aj = [A.get(k, Z0_) for k in range(D + 1)]
    ran = [arb(0, (TAU ** k).upper()) for k in range(D + 1)]  # t^k for |t|<=TAU
    if uni and kappa[0] > 0:  # slope of al(n): dA/dn +- aa/kap
        dA = sum([k * Aj[k] * ran[k - 1] for k in range(2, D + 1)], Aj[1])
        slope = (dA + arb(0, (aa.abs_upper() / arb(kappa[0])).upper())) * TAU / HW
    alr = Aj[0] + sum([Aj[k] * ran[k] for k in range(1, D + 1)], Z0_) + arb(0, (aa.abs_upper() * min(P1, arb(1))).upper())
    cr = C[(0, 0)] + arb(0, sum([v.abs_upper() * TAU ** k[1] * arb(min(P1, arb(1))) ** k[0] for k, v in C.items() if k != (0, 0)], cc.abs_upper()).upper())
    pos_ok = all(v > 0 for v in mins)
    ok = bool(cover and iso and rate > 0 and pos_ok and zero_ok and inner and uni)
    print(' convergence rate %.3f; solutions in |p1|<=%s |p2|<=%s; cones: kappa %s growth %s; positivity of Z, U-2Z, S, w %s %s' % (rate, f3(P1), f3(P2),
          kappa and kappa[0], kappa and '%.3f' % kappa[1], ['%.3g' % v for v in mins], pos_ok))
    others = bool(rate > 0 and pos_ok and zero_ok and g3 > 0 and all(v > 0 for v in lows) and e.c[0] > 0)
    exp = False
    if kind == 'neighbour':
        ylow = rng(y).lower()
        exp = bool(others and iso and not cover and ylow > rE and e2[0] > rB and e2[1] < -rB)
        print(' all orbits of the square have eta^/rEta >=', f3(ylow / rE))
    if kind.startswith('shift='):
        blow = rng(b).abs_lower()
        exp = bool(prove.unshifted and others and iso and not cover and blow > rB)
        print(' all orbits of the square have |B^|/rB >=', f3(blow / rB))
    if kind == 'small_block': exp = bool(others and cover and not iso and th2 > 1)
    return dict(ok=ok, expected=exp, j=j, n=['%.2f' % (4 * j / NP), '%.2f' % (4 * (j + 1) / NP)], al=[lo(alr), hi(alr)], c=[lo(cr), hi(cr)], slope=slope and [lo(slope), hi(slope)],
                th=[hi(th1), hi(th2)], P=[hi(P1), hi(P2)], kappa=kappa and kappa[0], rate=round(rate, 4), steps=len(hs), hsum=sum(int(float(h * 2 ** 20)) for h in hs))
# ---------- joining the pieces ----------
def at(o, r, t):
    """enclosures of al and c for the solution of a piece at its end t (= TAU or -TAU)"""
    Pa, Pb = arb(r['P'][0]), arb(r['P'][1])
    p1 = arb(0, Pa.upper())
    al = sum([v * t ** k for k, v in o['A'].items() if k], o['A'][0]) + o['aa'] * p1
    c = arb(0)
    for i in range(D // WT[0], -1, -1): c = c * p1 + sum([v * t ** k for (i_, k), v in o['C'].items() if i_ == i and k], o['C'].get((i, 0), Z0_))
    return al, c + o['cc'] * arb(0, Pb.upper())
def into(a, ra, ta, b, rb, tb, n):
    """True if the solution of piece a at t=ta (exponent n) lies in the square of piece b at t=tb and stays in the block of b"""
    if rb['hsum'] < ra['hsum']: return False         # the block of b must begin at the same x or later
    pw = lambda t: [arb(1)] + [t ** k for k in range(1, D + 1)]
    pa, pb = pw(ta), pw(tb)
    P1, P2 = arb(ra['P'][0]), arb(ra['P'][1])
    al = at(a, ra, ta)[0]
    box = [E0, SIG0, REta, RB]
    good = []
    for nm, th, rr in (('Y', ra['th'][0], REta), ('g', ra['th'][1], RB)):
        co = lambda o, k: (lambda v: v[0] + (al - o['al0']) * v[1] + (n - node(o['j'])) * v[2])(o[nm].get(k, (Z0_, Z0_, Z0_)))
        dif = supp({k: co(a, k) - co(b, k) for k in set(a[nm]) | set(b[nm])}, box)
        good.append(((arb(th) * rr + dif) / rr).upper())
    q0 = (sum([a['A'][k] * pa[k] for k in a['A']], Z0_) - sum([b['A'][k] * pb[k] for k in b['A']], Z0_)) / b['aa']
    q1 = a['aa'] / b['aa']
    m1 = (q0.abs_upper() + q1.abs_upper() * P1).upper()
    I = range(D // WT[0] + 1)
    ca = [sum([v * pa[k] for (i_, k), v in a['C'].items() if i_ == i], Z0_) for i in I]
    cb_ = [sum([v * pb[k] for (i_, k), v in b['C'].items() if i_ == i], Z0_) for i in I]
    for i in I:                                      # C_b(tb, q0+q1*p1) as a polynomial in p1
        for l in range(i + 1): ca[l] = ca[l] - cb_[i] * math.comb(i, l) * (q0 ** (i - l) if i > l else 1) * (q1 ** l if l else 1)
    m2 = ((sum([v.abs_upper() * (P1 ** i if i else 1) for i, v in enumerate(ca)], Z0_) + a['cc'].abs_upper() * P2) / b['cc'].abs_lower()).upper()
    return [float(v) for v in good + [m1, m2]] if all(v < 1 for v in good + [m1, m2]) else False
def glue(fn, results, out=None):
    S = read_start(fn)
    R = {}
    for f in results:
        for l in open(f):
            if l.startswith('PIECE '):
                o = json.loads(l[6:])
                assert o['j'] not in R, 'piece twice'
                R[o['j']] = o
    ok = sorted(R) == list(range(NP)) and all(R[j]['ok'] is True for j in R)
    print('pieces with ok=true: %d of %d' % (sum(R[j]['ok'] is True for j in R), NP))
    worst = [0.0] * 4
    joined = 0
    rows = []
    for j in range(NP):
        if j == 0: rows.append((0, *at(S[0], R[0], -TAU)))
        if j == NP - 1:
            rows.append((NP, *at(S[j], R[j], TAU)))
            break
        n = node(j) + HW
        r = into(S[j], R[j], TAU, S[j + 1], R[j + 1], -TAU, n) or into(S[j + 1], R[j + 1], -TAU, S[j], R[j], TAU, n)
        if r:
            joined += 1
            worst = [max(x, y) for x, y in zip(worst, r)]
        else: print('NOT JOINED: pieces %d and %d' % (j, j + 1))
        x, y = at(S[j], R[j], TAU), at(S[j + 1], R[j + 1], -TAU)
        rows.append((j + 1, x[0].intersection(y[0]), x[1].intersection(y[1])) if r else (j + 1, x[0].union(y[0]), x[1].union(y[1])))
    ok = ok and joined == NP - 1
    print('joints: %d of %d; largest values (must be below 1): eta^ %.3f B^ %.3f p1 %.3f p2 %.3f' % (joined, NP - 1, *worst))
    sl = [[arb(v) for v in R[j]['slope']] for j in range(NP) if R[j]['slope']]
    dec = len(sl) == NP and all(v[1] < 0 for v in sl)
    if sl: print('difference quotients of al(n): all in [%s, %s]; al strictly decreasing: %s' % (lo(min([v[0] for v in sl], key=float), 6), hi(max([v[1] for v in sl], key=float), 6), dec))
    for k, al, c in rows:
        if k % (NP // 4) == 0: print('n = %d: al in [%s, %s]  c in [%s, %s]' % (4 * k // NP, lo(al, 12), hi(al, 12), lo(c, 9), hi(c, 9)))
    if out:
        with open(out, 'w') as f:
            f.write('# n, lower and upper bound of al, lower and upper bound of c (collapse_family.py glue)\n')
            for k, al, c in rows: f.write('%.2f %s %s %s %s\n' % (4 * k / NP, lo(al, 12), hi(al, 12), lo(c, 9), hi(c, 9)))
    print('RESULT glue ok=%s' % bool(ok and dec))
    return ok and dec
def main(a):
    cb.PREC = PREC
    ctx.prec = PREC
    if a[0] == 'start':
        make_start(a[1], int(a[2]) if len(a) > 2 else None)
        return 0
    if a[0] == 'piece':
        S = read_start(a[1])
        bad = 0
        for j in range(int(a[2]), int(a[-1]) + 1):
            print('START piece %d' % j, flush=True)
            r = prove(S[j])
            bad += not r['ok']
            print('PIECE ' + json.dumps(r), flush=True)
        print('RESULT pieces %s..%s ok=%s' % (a[2], a[-1], not bad))
        return 4 if bad else 0
    if a[0] == 'glue': return 0 if glue(a[1], a[3:], a[2]) else 4
    if a[0] == 'control':
        kind = a[3]
        if kind not in ('heat_sign', 'neighbour', 'small_block') and not kind.startswith('shift='): raise ValueError('unknown control')
        prove.unshifted = False
        print('START control family piece %s %s' % (a[2], kind), flush=True)
        o = read_start(a[1])[int(a[2])]
        try: r = prove(o, kind)
        except Refused as ex: r = dict(ok=False, expected=bool(kind.startswith('shift=') and prove.unshifted), stopped=str(ex))
        print('RESULT control family piece %s kind=%s ok=%s expected_refusal=%s %s' % (a[2], kind, r['ok'], r['expected'], r.get('stopped', '')))
        return 0 if r['expected'] and not r['ok'] else 5
    raise ValueError('unknown mode')
if __name__ == '__main__': sys.exit(main(sys.argv[1:]))
