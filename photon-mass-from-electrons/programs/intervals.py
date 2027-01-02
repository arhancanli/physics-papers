#!/usr/bin/env python3
"""A second program for the inequalities of Section 9, written from the text of that section alone.

Interval arithmetic on numpy arrays: after every operation both ends are moved outward by one unit in the last
place; exp, arcsin, arccos are widened by a relative 1e-14, mean values over circles by 1e-9.  The quarter plane
(u, |y|) of the coherent states is covered by rectangles, and every bound is evaluated on whole rectangles.
Differences to bounds.py: the growth of the second weight is exp(1.7 max(0, |Re zeta| - max(0, 4-u))) (1.5 at II);
the terms with three bonds are bounded role by role (middle or outer bond; one, two or three bonds in one family)
and added, without the factor 2 of the text; the operators n_O, z_O are tabulated on another net.
The quantity REFACE is the term U_0 (kappa/pi) U_f (Z_X + sup z_X) of the inequality for U_1 (here with U for U_0).
The program improves the start values START by iteration, then verifies the inequalities for the result.
Controls that must be refused: a hopping 20 per cent larger at fixed M, g, doping (omega, lambda, c_1 grow with the
root of 1.2 and e_1 falls with it), with a new search, and all four numbers 3 per cent smaller.

usage: intervals.py            (about one minute, below 280 MB)
"""
import math, sys, json, resource
from fractions import Fraction
from functools import reduce
import numpy as np

INF = np.inf
def up(x): return np.nextafter(x, INF)
def dn(x): return np.nextafter(x, -INF)
WID = 1e-14
TAU = 1e-6

class I:
    __slots__ = ("lo", "hi")
    def __init__(s, lo, hi=None):
        s.lo = np.asarray(lo, dtype=float); s.hi = s.lo if hi is None else np.asarray(hi, dtype=float)
    def __add__(a, b):
        b = J(b); lo = a.lo + b.lo
        return I(np.where((a.lo >= 0) & (b.lo >= 0), np.maximum(0, dn(lo)), dn(lo)), up(a.hi + b.hi))
    __radd__ = __add__
    def __neg__(a): return I(-a.hi, -a.lo)
    def __sub__(a, b): return a + (-J(b))
    def __rsub__(a, b): return J(b) + (-a)
    def __mul__(a, b):
        b = J(b)
        if np.all(a.lo >= 0) and np.all(b.lo >= 0):
            return I(np.maximum(0, dn(a.lo * b.lo)), up(a.hi * b.hi))
        c = [a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi]
        return I(dn(reduce(np.minimum, c)), up(reduce(np.maximum, c)))
    __rmul__ = __mul__
    def __truediv__(a, b):
        b = J(b); assert np.all(b.lo > 0)
        return a * I(dn(1 / b.hi), up(1 / b.lo))
    def __rtruediv__(a, b): return J(b) / a
    def abs(a):
        return I(np.where((a.lo <= 0) & (a.hi >= 0), 0, np.minimum(abs(a.lo), abs(a.hi))), np.maximum(abs(a.lo), abs(a.hi)))
def J(x): return x if isinstance(x, I) else I(x)
def q(a, b=1):                      # exact rational as an interval
    f = float(Fraction(a) / Fraction(b)); return I(dn(f), up(f))
def sqrt(a): return I(np.maximum(0, dn(np.sqrt(np.maximum(0, a.lo)))), up(np.sqrt(a.hi)))
def mono(f, a): return I(f(a.lo) * (1 - WID), f(a.hi) * (1 + WID))      # f increasing, >= 0
def exp(a): return mono(np.exp, a)
def arccos(a):                      # decreasing, a within [0,1]
    return I(np.maximum(0, np.arccos(a.hi) * (1 - WID) - 1e-15), np.arccos(a.lo) * (1 + WID) + 1e-15)
def arcsin(a): return I(np.arcsin(a.lo) * (1 - WID), np.arcsin(a.hi) * (1 + WID))
def imin(a, b): b = J(b); return I(np.minimum(a.lo, b.lo), np.minimum(a.hi, b.hi))
def imax(a, b): b = J(b); return I(np.maximum(a.lo, b.lo), np.maximum(a.hi, b.hi))
def sup(a): return I(0.0, float(np.max(a.hi)))
def H(x): return I(0.0, x)          # a non-negative quantity known by an upper bound
PI = I(math.pi, up(math.pi))

K0, R1, NMAX, MMAX = 19, 2.3, 44, 22
WF = q(21, 20)
OPS = ("X", "Y", "S", "R", "C", "YC", "V1", "V2", "V3", "V4")
fact = math.factorial

def rootq(num, den=1):
    f = float(Fraction(num, den)); return sqrt(I(dn(f), up(f)))
# mass of the circle |zeta| = sqrt(m): p_m = m! (e/m)^(m/2)
def pm(m):
    if m == 0: return I(1.0)
    f = float(Fraction(fact(m) ** 2, m ** m)); return sqrt(I(dn(f), up(f)) * exp(I(float(m))))
PM = [pm(m) for m in range(MMAX + 2)]

def normal(n, k):                   # :X^n: |k>  as {j: interval}, all entries positive
    return {k + n - 2 * i: rootq(math.comb(n, i) ** 2 * fact(k) * fact(k + n - 2 * i), fact(k - i) ** 2) for i in range(min(n, k) + 1)}
def Yv(v):
    w = {}
    for j, c in v.items():
        if j > 0: w[j - 1] = w.get(j - 1, I(0.0)) + rootq(j) * c
        w[j + 1] = w.get(j + 1, I(0.0)) - rootq(j + 1) * c
    return w
def plus(v, k, c):
    w = dict(v); w[k] = w.get(k, I(0.0)) + c; return w

NORMAL = [[normal(n, k) for n in range(NMAX + 1)] for k in range(K0 + 1)]

class Norm:
    """weights of atoms: G^k, and W exp(sig max(0,u-4)) for coherent states."""
    def __init__(s, G, sig, kap):
        s.G, s.sig, s.kap = q(G), q(sig), kap
        def tail(r):                # sum over k > K0 of r^k (e/k)^(k/2) times the growth of the weight
            t = I(0.0); rr = J(r)
            for k in range(K0 + 1, 120):
                f = float(Fraction(1, k ** k)) if k ** k < 10 ** 300 else 0.0
                lg = k * math.log(R1) + k / 2 * (1 - math.log(k)) + float(s.sig.hi) * max(0., math.sqrt(k) - 4)
                t = t + math.exp(lg) * (1 + 1e-9) * (float(r) / R1 if k else 1)
            return t * I(1, 1 + 1e-9)
        # smallest W with e^{-r^2/2}[sum G^k r^k/sqrt k! + W tail] <= W for all r <= r1, on 2000 boxes
        rs = np.linspace(0, R1, 2001); r = I(rs[:-1], rs[1:])
        su, p = I(0.0), I(1.0)
        for k in range(1, K0 + 1):
            p = p * r * s.G; su = su + p / rootq(fact(k))
        e = exp(-(I(r.lo) * I(r.lo)) * 0.5)
        T = tail(R1)
        need = su * e / (1 - T * e)
        s.W = I(float(np.max(need.hi)) * (1 + 1e-12))
    def circ(s, j):                 # norm of the state |j>, j > K0, as an integral over the circle
        return pm(j) / rootq(fact(j)) * s.W * exp(s.sig * I(0.0, max(0.0, up(math.sqrt(j)) - 4)))
    def numbers(s):
        """NV[O][k]: norm of O|k> without |0>;  VA[O][k]: coefficient of |0>."""
        kap = s.kap; kp = [I(1.0)]
        for i in range(NMAX + 2): kp.append(kp[-1] * kap)
        wt = {j: None for j in range(1, K0 + NMAX + 4)}
        gp = I(1.0)
        for j in wt:
            if j <= K0: gp = gp * s.G; wt[j] = gp
            else: wt[j] = s.circ(j)
        s.Gk = [I(1.0)] + [wt[k] for k in range(1, K0 + 1)]
        NV = {O: [] for O in OPS}; VA = {O: [] for O in OPS}
        for k in range(K0 + 1):
            N = NORMAL[k]; ser = {O: [] for O in OPS}
            ser["X"] = [(I(1.0), N[1])]
            ser["Y"] = [(I(1.0), Yv({k: I(1.0)}))]
            ser["V2"] = [(I(1.0), N[2])]
            ser["V1"] = [(kp[2] / 8, N[2])]
            ser["V4"] = [(I(1.0), plus(Yv(Yv({k: I(1.0)})), k, I(1.0))), (kp[2] * 0.5, {k: I(1.0)})]
            for n in range(NMAX + 1):
                c = q(1, fact(n))
                if n % 2:
                    ser["S"].append((kp[n - 1] * c, N[n]))
                    v = Yv(N[n]); ser["V3"].append((kp[n - 1] * c, plus(v, k, I(-1.0)) if n == 1 else v))
                else:
                    ser["C"].append((kp[n] * c, N[n])); ser["YC"].append((kp[n] * c, Yv(N[n])))
                    if n: ser["R"].append((kp[n - 1] * c, N[n])); ser["V4"].append((kp[n] * c, Yv(Yv(N[n]))))
                    if n > 2: ser["V1"].append((kp[n - 2] * c * 0.5, N[n]))
            for O in OPS:
                nv, va, last = I(0.0), I(0.0), []
                for c, v in ser[O]:
                    a = I(0.0)
                    for j, x in v.items():
                        if j: a = a + x.abs() * wt[j]
                        else: va = va + c * x.abs()
                    nv = nv + c * a; last.append(float((c * a).hi))
                if len(last) > 5:   # the tail of the series: successive terms shrink by more than 2
                    assert last[-1] < 1e-18 and last[-1] < 0.5 * last[-2] < 0.25 * last[-3]
                    nv = nv + 2 * last[-1]
                NV[O].append(float(nv.hi)); VA[O].append(float(va.hi))
        s.NV = {O: np.array(NV[O]) for O in OPS}; s.VA = {O: np.array(VA[O]) for O in OPS}

CG = np.arange(0, 81) * 0.05
def growth(sig):
    """mean over the circle |zeta| = sqrt m of the growth exp(sig max(0, |Re zeta| - c)), c = max(0, 4 - u):
    u is 1-Lipschitz in x, so the weight exp(sig max(0, u - 4)) grows at most by this on the half of the circle
    that leads away from 0, and by 1 on the other half (for m > 16 the exponential is taken on both halves).
    Returns a table over the grid CG of c (upper sums, the integrand falls with the angle and with c)."""
    th = np.linspace(0, math.pi / 2, 1001); cs = np.cos(th[:-1]) * (1 + 1e-15) + 1e-15
    out = [np.ones(len(CG))]
    for m in range(1, MMAX + 2):
        a = np.array([np.mean(np.exp(sig * np.maximum(0.0, math.sqrt(m) * cs - c))) for c in CG]) * (1 + 1e-9)
        out.append((1 + a) / 2 if m <= 16 else a)
    return np.array(out)

GROWTH = {}

class Boxes:
    """coherent states on boxes of (u, |y|)."""
    def __init__(s, u, y, kap, sigs, far=None):
        # far = None: ordinary boxes;  "y": y >= y1, u in the box;  "ray": everything beyond, by scaling from the origin
        s.u, s.y, s.far = u, y, far
        ku = kap * u
        one = np.ones_like(u.hi)
        if far == "ray": t = I(one); x = PI * 0.5 * u
        else:
            t = imin(ku, 1.0)
            xs = arcsin(imin(ku, 1.0)) / kap; xb = PI * 0.5 * u
            x = I(u.lo, np.where(ku.hi <= 1, np.minimum(xs.hi, xb.hi), xb.hi))
        sn = imin(t * 2, 1.0)
        eps = exp(-(kap * kap) * 0.5)
        zlo = np.maximum(R1, sqrt(u * u + y * y).lo)
        keep = (x * x + y * y).hi > R1 * R1
        s.keep = keep
        pick = lambda a: I(a.lo[keep], a.hi[keep])
        u, y, t, x, sn = map(pick, (u, y, t, x, sn)); zlo = zlo[keep]; s.u, s.y = u, y
        s.En = eps * u * u + y * y if far is None else (y * y if far == "y" else eps * u * u + y * y)
        d = arccos(t) / kap
        if far == "ray": d = I(np.zeros_like(u.hi))
        frac = [I(np.zeros_like(u.hi))]
        ev = [exp(-(I(zlo) * I(zlo)) * 0.5)]
        for m in range(1, MMAX + 2):
            rm = rootq(m)
            a = np.minimum(1.0, np.maximum(0.0, dn(d.lo / rm.hi)))
            f = arccos(I(a, a)) / PI; f = I(np.zeros_like(a), np.where(d.lo >= rm.hi, 0.0, f.hi))
            frac.append(f)
            g = np.maximum(0.0, dn(zlo - rm.hi)); ev.append(exp(-(I(g) * I(g)) * 0.5))
        s.E0 = ev[0].hi
        z = I(np.zeros_like(u.hi)); cst = lambda c: I(np.full_like(u.hi, float(c.hi)))
        kp = [I(1.0)]
        for i in range(MMAX + 2): kp.append(kp[-1] * kap)
        M = MMAX
        C = [cst(kp[m] * q(1, fact(m))) * (sn if m % 2 else 1.0) for m in range(M + 1)]
        S = [u * 2] + [cst(kp[m - 1] * q(1, fact(m))) * (1.0 if m % 2 else sn) for m in range(1, M + 1)]
        R = [u * t * 2] + [cst(kp[m - 1] * q(1, fact(m))) * (sn if m % 2 else 1.0) for m in range(1, M + 1)]
        def Yop(l):
            n = len(l); g = lambda m: l[m] if 0 <= m < n else z
            return [y * 2 * g(m) + g(m - 1) + g(m + 1) * float(m + 1) for m in range(n + 1)]
        V3 = Yop(S); V3[0] = u * y * 4 + t * t * 2
        YC = Yop(C); V4 = Yop(YC); V4[0] = V4[0] + 1.0
        V1 = [z, z, (t * t * 2 + kap * kap * 0.5) * 0.25] + [cst(kp[m - 2] * q(1, 2 * fact(m))) * (sn if m % 2 else 1.0) for m in range(3, M + 1)]
        lists = dict(X=[x * 2, cst(I(1.0))], Y=[y * 2, cst(I(1.0))], S=S, R=R, C=C, YC=YC, V1=V1, V2=[x * x * 4, x * 4, cst(I(1.0))], V3=V3, V4=V4)
        ci = np.floor(np.maximum(0.0, 4.0 - u.hi) / 0.05 - 1e-9).astype(int).clip(0, 80)
        gr = {h: GROWTH.setdefault(h, growth(float(h)) if h not in GROWTH else None) for h in sigs}
        s.N, s.Xo, s.Va, s.Nh = {}, {}, {}, {h: {} for h in sigs}
        for O, l in lists.items():
            n = xo = va = z; nh = {h: z for h in sigs}
            for m, o in enumerate(l[:M + 1]):
                a = o * PM[m]
                n = n + a; va = va + a * ev[m]
                xo = xo + a * frac[m] * (1 + 1e-6 if m <= 8 else 2.0)   # with the part of a crossed state along |0>
                for h in sigs: nh[h] = nh[h] + a * H(gr[h][m][ci])
            if len(l) > 5:          # tail of the series in m
                tl = (l[M] * PM[M] * 2).hi * (1e6 if sigs else 1) ; assert np.all(tl < 1e-15 * (1 + n.hi)), float(np.max(tl))
                n = n + I(tl); xo = xo + I(np.where(frac[M].hi > 0, 2 * tl, 2 * tl)); va = va + I(tl)
                for h in sigs: nh[h] = nh[h] + I(tl)
            if O == "V1":           # the component along |0> that the motion leaves
                th = PI * 0.5 * t
                kL = imin(x, kap * kap * (x * 0.5 + x * x * x * 0.6666666666666667))
                va = va + ev[0] * (u * u * imin(th * th, 1.0) + y * kL)
            s.N[O], s.Xo[O], s.Va[O] = n.hi, xo.hi, va.hi
            for h in sigs: s.Nh[h][O] = nh[h].hi

def edges(*pieces):
    e = [pieces[0][0]]
    for a, b, h in pieces:
        n = int(round((b - a) / h)); e += [a + (b - a) * (i + 1) / n for i in range(n)]
    return np.array(e)

def regions(kap, sigs):
    ub = float(1 / kap.lo)
    eu = edges((0, 5, .05), (5, ub, .005), (ub, ub + .05, .05), (ub + .05, 20, .15))
    ey = edges((0, .4, .02), (.4, 4, .06), (4, 20, .25))
    a, b = np.meshgrid(np.arange(len(eu) - 1), np.arange(len(ey) - 1), indexing="ij"); a, b = a.ravel(), b.ravel()
    out = []
    n = len(a); step = 8000
    for i in range(0, n, step):
        aa, bb = a[i:i + step], b[i:i + step]
        out.append(Boxes(I(eu[aa], eu[aa + 1]), I(ey[bb], ey[bb + 1]), kap, sigs))
    ok = eu[1:] <= ub + .0501
    out.append(Boxes(I(eu[:-1][ok], eu[1:][ok]), I(np.full(ok.sum(), 20.0)), kap, sigs, far="y"))
    g = np.linspace(0, 20, 401); T = np.full(400, 20.0)
    out.append(Boxes(I(np.r_[g[:-1], T], np.r_[g[1:], T]), I(np.r_[T, g[:-1]], np.r_[T, g[1:]]), kap, sigs, far="ray"))
    return out

class Table:
    """n_O, z_O, C_O over all atoms in one norm, for given mu, mu_f."""
    def __init__(s, norm, regs, hat, sigma, mu, muf, cross):
        W, w0 = norm.W, 1 + J(mu)
        chi = I(1.0)
        if cross:
            for _ in range(8): chi = chi * (1 + J(muf))
            for _ in range(4): chi = chi * WF
        s.chi = chi
        k = np.arange(1, K0 + 1)
        Gk = I(np.array([float(g.lo) for g in norm.Gk]), np.array([float(g.hi) for g in norm.Gk]))
        s.n0, s.z0, s.parts = {}, {}, []
        num = dict(n={}, z={}, c={})
        for O in OPS:
            nn = (H(norm.NV[O]) + w0 * H(norm.VA[O])) / Gk; zz = w0 * H(norm.VA[O]) / Gk
            s.n0[O] = H(float(nn.hi[0])); s.z0[O] = H(float(zz.hi[0]))
            num["n"][O] = H(nn.hi[1:]); num["z"][O] = H(zz.hi[1:]); num["c"][O] = H(np.zeros(K0))
        s.parts.append((I(k.astype(float)), num["n"], num["z"], num["c"], None))
        for B in regs:
            g = exp(q(Fraction(str(sigma))) * imax(B.u - 4.0, 0.0)) if hat else I(1.0)
            w = W * I(g.lo)
            n, z, c = {}, {}, {}
            for O in OPS:
                v = w0 * H(B.Va[O]) / w
                n[O] = H(((H(B.Nh[sigma][O]) if hat else H(B.N[O]) + (chi - 1) * H(B.Xo[O])) + I(B.E0) * s.n0[O] / w + v).hi)
                z[O] = H(v.hi); c[O] = H((chi * H(B.Xo[O])).hi) if cross else None
            s.parts.append((B.En, n, z, c, B))
    def sup(s, f, kind):
        """sup of f/En (1), f/max(En,2) (2), f/En^(1/2) ('h'), f (0); f maps (n,z,c,En) to an array."""
        best = 0.0
        for En, n, z, c, B in s.parts:
            v = f(n, z, c)
            e = {1: lambda: I(En.lo), 2: lambda: I(np.maximum(2.0, En.lo)), "h": lambda: sqrt(I(En.lo)), 0: lambda: I(np.ones_like(En.lo))}[kind]()
            best = max(best, float(np.max((v / e).hi)))
        return H(best)

def solve(pt, norm, regs, hat=False, sigma=None, hatdata=None, eta=None, start=None, given=None, mute=()):
    """iterate the inequalities (given=None) or verify given numbers; returns a dictionary."""
    lam, om, c1, rho, e0, kap = pt["lam"], pt["om"], pt["c1"], pt["rho"], pt["e0"], pt["kap"]
    c4 = c1 * c1 * 0.5; io2 = 1 / (om * om); kpi = kap / PI
    PL = [(6 * io2, "X", "X"), (5 * c1, "S", "Y"), (5 * c1, "Y", "S"), (5 * rho * c1, "R", "Y"), (5 * rho * c1, "Y", "R"), (10 * c4, "YC", "Y"), (10 * c4, "Y", "YC")]
    PO = PL[3:5]
    V = lambda f: f("V1") + io2 * f("V2") + c1 * f("V3") + c4 * (f("V4") + 0.1)
    cross = not hat
    U0, Uo, U1, Uf = map(float, given if given else (start or (0.2, 0.03, 0.0 if hat else 0.003, 0.0 if hat else 0.003)))
    old = None
    for it in range(150):
        u0, uo, u1, uf = J(U0), J(Uo), J(U1), J(Uf)
        U = u0 + u1
        mu = (u0 + uo) * 0.5 + u1; muf = uf / (4 * e0) if cross else I(0.0)
        T = Table(norm, regs, hat, sigma, mu, muf, cross)
        A1 = {}; A2 = {}; Z1 = {}; Z2 = {}; N2 = {}; ZZ = {}
        for O in OPS:
            A1[O] = T.sup(lambda n, z, c: n[O], 1); A2[O] = T.sup(lambda n, z, c: n[O], 2)
            Z1[O] = T.sup(lambda n, z, c: z[O], 1); Z2[O] = T.sup(lambda n, z, c: z[O], 2)
        for O in ("X", "Y", "S", "R", "YC", "C"):
            N2[O] = T.sup(lambda n, z, c: n[O] * n[O], 1); ZZ[O] = T.sup(lambda n, z, c: z[O] * z[O], 1)
        pos = lambda a: H(max(0.0, float(a.hi)))
        Phi = lambda a, b: b * u0 + pos(a - I(b.hi)) * uo + a * u1       # a = |f|_1, b = |f|_2
        P = {O: T.n0[O] + Phi(A1[O], A2[O]) for O in OPS}; Z = {O: T.z0[O] + Phi(Z1[O], Z2[O]) for O in OPS}
        sC, sz = T.sup(lambda n, z, c: n["C"], 0), T.sup(lambda n, z, c: z["C"], 0)
        sC = imax(sC, T.n0["C"]); Cs = (1 + U) * imax(sC, P["C"])
        PhY2 = Phi(N2["Y"], T.sup(lambda n, z, c: n["Y"] * n["Y"], 2))
        jj = {(O, Q): sqrt(ZZ[O]) * sqrt(N2[Q]) for _, O, Q in PL}; jj["Y", "Y"] = sqrt(ZZ["Y"]) * sqrt(N2["Y"])
        t = lambda nC, nY: 2 * c4 * (25 * nC * (P["Y"] * P["Y"] + PhY2) + 50 * Cs * imax(nY * P["Y"], nY * nY * 0.5))
        def k(n, z=None, c=None):
            r = V(lambda O: n[O]) + t(n["C"], n["Y"])
            for w, O, Q in PL: r = r + w * imax(n[O] * P[Q], n[O] * n[O] * 0.5)
            return r
        face = (lambda n: n["X"] * n["X"] * io2 / eta + kpi * uf * n["X"]) if cross else (lambda n: 0.0)
        # triples with the bond b in |0> at the end
        tp = c4 * (25 * (Z["C"] * (P["Y"] * P["Y"] + PhY2) + sz * (2 * A1["Y"] * P["Y"] + N2["Y"]) * U)
                   + 50 * (Z["Y"] * (P["C"] * P["Y"] + sC * Phi(A1["Y"], A2["Y"])) + sC * Z1["Y"] * U * P["Y"] + 0.5 * U * jj["Y", "Y"] * (P["C"] + sC)))
        # triples with a marked family of size um: all sets of families on the three bonds (one, two or three
        # bonds in one family), hits of members of the family through b, and refillings by marked families
        PC, PY, NY = P["C"], P["Y"], N2["Y"]; pC, pY = A1["C"] + Z["C"], A1["Y"] + Z["Y"]
        aa = 0.5 * sqrt(N2["C"] * NY); bb = 0.5 * (sqrt(ZZ["Y"] * N2["C"]) + sqrt(ZZ["C"] * NY)); jY = jj["Y", "Y"]
        Dall = pC * (PY * PY + 0.5 * NY * U) + 2 * PC * pY * PY + 0.5 * PC * NY + 2 * aa * (PY + U * pY) + 0.5 * sC * NY \
            + U * (PC * jY + 2 * bb * PY + sC * jY + 0.5 * sz * NY)
        kk = T.sup(lambda n, z, c: 25 * (n["C"] * (2 * pY * PY + 0.5 * NY) + z["C"] * (PY * PY + 0.5 * NY * U))
                   + 50 * (n["Y"] * (pC * PY + PC * pY + aa) + z["Y"] * (PC * PY + aa * U) + n["Y"] * n["Y"] * 0.5 * pC), 1) \
            + 100 * (aa * pY + bb * PY) + 50 * (jY * (PC + sC) + 0.5 * sz * NY)
        tmark = lambda um: c4 * um * (75 * Dall * (1 + U) + U * kk)
        refz = kpi * uf * (Z["X"] + T.sup(lambda n, z, c: z["X"], 0)) if cross else I(0.0)
        r = V(lambda O: Z[O]) + tp + refz
        for w, O, Q in PL: r = r + w * (Z[O] * P[Q] + 0.5 * U * jj[O, Q])
        k1 = T.sup(k, 1)
        B = V(lambda O: T.n0[O]) + t(T.n0["C"], T.n0["Y"])
        for w, O, Q in PL: B = B + w * T.n0[O] * P[Q]
        L0 = B + (k1 + r) * u0
        def Mk(um):
            Pp = {O: A1[O] * um + um * Z[O] for O in OPS}; Zp = {O: Z1[O] * um for O in OPS}
            kp_ = lambda n, z, c: sum((w * (n[O] * Pp[Q] + um * z[O] * P[Q]) for w, O, Q in PL), um * V(lambda O: z[O]))
            rp = V(lambda O: Zp[O]); s0 = I(0.0); sj = I(0.0)
            for w, O, Q in PL:
                rp = rp + w * (Zp[O] * P[Q] + Z[O] * Pp[Q] + 0.5 * um * jj[O, Q] + 0.5 * um * U * sqrt(ZZ[O]) * sqrt(ZZ[Q])); s0 = s0 + w * T.n0[O] * Pp[Q]; sj = sj + w * jj[O, Q]
            return s0 + U * (T.sup(kp_, 1) + um * sj + rp) + tmark(um)
        ko = T.sup(lambda n, z, c: sum((w * imax(n[O] * P[Q], n[O] * n[O] * 0.5) for w, O, Q in PO), I(0.0)), 1)
        Lo = Mk(uo) + (k1 + r) * uo + sum((w * T.n0[O] * P[Q] for w, O, Q in PO), I(0.0)) \
            + u0 * (ko + sum((w * (Z[O] * P[Q] + 0.5 * U * jj[O, Q]) for w, O, Q in PO), I(0.0)))
        res = dict(W=norm.W, mu=mu, muf=muf, k1=k1, r=r, PX=P["X"])
        if hat: L1 = Lf = I(0.0); C1 = None
        else:
            hU, hW = J(hatdata["U0"]), hatdata["W"]; sg = q(Fraction(str(hatdata["sigma"]))); ratio = norm.W / hW
            def K(nu, O):
                best = 0.0; plain = 0.0
                for En, n, z, c, Bx in T.parts:
                    e = {1: I(En.lo), 0.5: sqrt(I(En.lo)), 0: I(np.ones_like(En.lo))}[nu]
                    v = c[O] / e; plain = max(plain, float(np.max(v.hi)))
                    if Bx is None: continue
                    uu = np.maximum(Bx.u.lo, 1 / float(kap.lo)) if Bx.far == "ray" else Bx.u.lo
                    best = max(best, float(np.max((v * ratio * exp(-(sg * I(np.maximum(0.0, dn(uu - 4.0)))))).hi)))
                return hU * H(best) + u1 * H(plain)
            K1 = {O: K(1, O) for O in OPS}; Kh = {O: K(.5, O) for O in ("X", "Y", "S", "R", "YC", "C")}; KC0 = K(0, "C")
            s_half = lambda O: T.sup(lambda n, z, c: c[O], "h")
            rY, rC, zY, zC = sqrt(NY), sqrt(N2["C"]), sqrt(ZZ["Y"]), sqrt(ZZ["C"])
            def tcr(sig):           # a triple whose middle or outer bond crosses
                return c4 * (25 * K1["C"] * (PY * PY + 0.5 * NY * U) + 50 * K1["Y"] * (PC * PY + aa * U)
                             + sig * (25 * Kh["C"] * rY * PY + 12.5 * NY * KC0 + 25 * Kh["Y"] * (rC * PY + rY * (PC + sC))))
            Xo = K1["C"] * PY + 0.5 * Kh["C"] * rY + PC * K1["Y"] + 0.5 * Kh["Y"] * rC; Xm = 2 * (K1["Y"] * PY + 0.5 * Kh["Y"] * rY)
            tpart = c4 * (50 * T.n0["Y"] * Xo + 25 * T.n0["C"] * Xm
                + U * (T.sup(lambda n, z, c: 50 * n["Y"] * Xo + 25 * n["C"] * Xm, 1) + 100 * aa * K1["Y"] + 25 * NY * K1["C"]
                       + 50 * Z["Y"] * Xo + 25 * Z["C"] * Xm + 25 * zY * (Kh["C"] * PY + Kh["Y"] * (PC + sC)) + 25 * (zC * Kh["Y"] * PY + sz * rY * Kh["Y"])))
            def CR(sig):
                x = V(lambda O: K1[O]) + tcr(sig) + kpi * K1["X"] * uf + 2 / om * u1 * s_half("X")
                for w, O, Q in PL: x = x + w * (K1[O] * P[Q] + 0.5 * sig * Kh[O] * sqrt(N2[Q]))
                return x
            C1, C2 = CR(1.0), CR(2.0)
            kf1 = T.sup(lambda n, z, c: k(n) + face(n), 1)
            Qm = imax(kf1, 4 * eta + 4 * C1 / e0)
            cp = T.sup(lambda n, z, c: sum((w * n[O] * K1[Q] for w, O, Q in PL), I(0.0)), 1)
            L1 = Mk(u1) + C2 + C1 * U + sum((w * T.n0[O] * K1[Q] for w, O, Q in PL), I(0.0)) + tpart \
                + U * (cp + sum((w * (Z[O] * K1[Q] + 0.5 * sqrt(ZZ[O]) * Kh[Q]) for w, O, Q in PL), I(0.0))) \
                + kpi * uf * (T.n0["X"] + U * A1["X"]) + (Qm + r + 4 * C1 / e0) * u1
            REFACE = U * refz                       # refilling by a family without faces next to a face
            if "REFACE" not in mute: L1 = L1 + REFACE
            Lf = 4 * C1 + (Qm + r + C1 + 4 * C1 / e0) * uf
            margin = INF
            for En, n, z, c, Bx in T.parts:
                if Bx is not None and Bx.far: continue
                margin = min(margin, float(np.min((I(En.lo) - k(n) - face(n)).lo)))
            res.update(C=C1, Q=Qm, bonds=margin - float(r.hi), faces=4 * (e0 * (1 - 4 * eta) - 8 * C1), eta_need=kpi * P["X"], reface=REFACE)
            M_ = 9000.0
            site = kap * P["R"] + rho * kap * P["S"] + q(12, 9000) * (P["Y"] * P["S"] + U * sqrt(N2["Y"]) * sqrt(N2["S"]) + P["V3"] + 1.0)
            res["theta"] = 6 * (exp(-(kap * kap) * 0.5) - site)
            room = INF
            for En, n, z, c, Bx in T.parts:
                if Bx is not None and Bx.far: continue
                extra = c1 * (kap * n["R"] + rho * kap * n["S"] + q(24, 9000) * (imax(n["S"] * P["Y"], n["S"] * n["S"] * .5) + imax(n["Y"] * P["S"], n["Y"] * n["Y"] * .5) + n["V3"] + 1.0))
                room = min(room, float(np.min((I(En.lo) - k(n) - face(n) - extra * 2.0).lo)))
            res["room"] = room - float(r.hi)
        L = [float(x.hi) for x in (L0, Lo, L1, Lf)]
        if given:
            res.update(ok=all(a <= b for a, b in zip(L, (U0, Uo, U1, Uf))), L=L, U=[U0, Uo, U1, Uf], U0=U0); return res
        if max(L) > 5 or not all(map(math.isfinite, L)): return None
        # fixed point of the left sides plus TAU, so that the inequalities hold with room; Aitken steps
        cur = [U0, Uo, U1, Uf]; new = [a + TAU if a or not hat else 0.0 for a in L]; done = max(abs(a - b) for a, b in zip(new, cur)) < TAU / 4
        if old and it % 4 == 3:
            for i in range(4):
                d0, d1 = cur[i] - old[i], new[i] - cur[i]
                if d0 and 0 < d1 / d0 < 0.995: new[i] = cur[i] + min(d1 / (1 - d1 / d0), 0.3 * cur[i])
            old = None
        else: old = cur
        if done: break
        U0, Uo, U1, Uf = new
    return solve(pt, norm, regs, hat, sigma, hatdata, eta, given=[U0, Uo, U1, Uf], mute=mute)

def point(lam, om, c1, rho, e0):
    lam = Fraction(lam); k = sqrt(1 / (2 * q(lam)))
    return dict(lam=q(lam), om=q(om), c1=q(c1), rho=q(rho), e0=q(e0), kap=k)
POINTS = {"I": (("18", "50", "0.00396", "0.3", "0.1355"), "1.2", "1.7", "1.3"), "II": (("20", "50", "0.004", "0.5", "0.1365"), "1.22", "1.5", "1.3")}

START = {"I": ((0.23779, 0.05876, 0, 0), (0.18056, 0.02716, 0.00253, 0.00216)), "II": ((0.23721, 0.09738, 0, 0), (0.185, 0.047, 0.0026, 0.002))}

def prepare(name, scale=None):
    p, G, sg, Gh = POINTS[name]
    pt = point(*p)
    if scale:                       # hopping larger by the factor scale: omega, lambda, c1 grow with its root, e1 falls
        rt = Fraction(math.sqrt(scale)); pt = point(Fraction(p[0]) * rt, Fraction(p[1]) * rt, Fraction(p[2]) * rt, p[3], Fraction(p[4]) / rt)
    regs = regions(pt["kap"], [sg]); nm = Norm(G, "0", pt["kap"]); nm.numbers(); nh = Norm(Gh, sg, pt["kap"]); nh.numbers()
    return pt, regs, nm, nh, sg

def bfactor(nm, kap):               # the number b of the lemma on the vector that does not vanish
    h = [I(1.0), kap]; best = float((nm.Gk[1] / h[1]).lo)
    for k in range(2, K0 + 1):
        h.append((kap * h[k - 1] + sqrt(I(float(k - 1))) * h[k - 2]) / sqrt(I(float(k)))); best = min(best, float((nm.Gk[k] / h[k]).lo))
    return min(best, float((nm.W / 1.08).lo))

def verdict(name, scale=None, mute=(), eta="0.083", m=0.34, quiet=False, damage=None):
    pt, regs, nm, nh, sg = prepare(name, scale)
    hat = solve(pt, nh, regs, hat=True, sigma=sg, start=START[name][0])
    if hat is None or not hat["ok"]: print(name, "second norm: refused"); return False
    hd = dict(U0=hat["U0"], W=nh.W, sigma=sg); e = q(eta)
    res = solve(pt, nm, regs, hatdata=hd, eta=e, start=START[name][1], mute=mute)
    if res is None: print(name, "no numbers found: refused"); return False
    if damage: res = solve(pt, nm, regs, hatdata=hd, eta=e, given=[damage * v for v in res["U"]], mute=mute)
    b = bfactor(nm, pt["kap"])
    tests = dict(inequalities=res["ok"], eta=float(res["eta_need"].hi) <= float(e.lo), Q=float(res["Q"].hi) < 1, bonds=res["bonds"] >= m, faces=float(res["faces"].lo) >= m,
                 theta=float(res["theta"].lo) >= 3.9, room=res["room"] >= m, mu=float(res["mu"].hi) <= b - 1, muf=float(res["muf"].hi) <= float((WF - 1).lo))
    good = all(tests.values())
    if not quiet:
        print("%s: %s  U=(%s)  hat U0=%.5f  W=%.3f hat W=%.3f" % (name, "CERTIFIED" if good else "refused " + str([a for a in tests if not tests[a]]), ", ".join("%.5f" % v for v in res["U"]), hat["U0"], float(nm.W.hi), float(nh.W.hi)))
        print("    bonds %.4f  faces %.4f  theta %.3f  room %.3f  eta needed %.5f  mu %.4f <= %.4f  mu_f %.5f  Q %.4f  r %.5f  C %.3e  REFACE %.2e" % (res["bonds"], float(res["faces"].lo),
              float(res["theta"].lo), res["room"], float(res["eta_need"].hi), float(res["mu"].hi), b - 1, float(res["muf"].hi), float(res["Q"].hi), float(res["r"].hi), float(res["C"].hi), float(res["reface"].hi)))
    return good

if __name__ == "__main__":
    bad = 0
    for name in POINTS:
        if not verdict(name): bad += 1
    print("controls, each must be refused:")
    for name in POINTS:
        if verdict(name, scale=1.2): bad += 1; print("   CONTROL ACCEPTED")
        if verdict(name, damage=0.97): bad += 1; print("   CONTROL ACCEPTED")
    print("peak memory %.0f MB" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (2**20 if sys.platform == "darwin" else 2**10)))
    print("RESULT:", "both points certified, all controls refused" if not bad else "%d problem(s)" % bad); sys.exit(1 if bad else 0)
