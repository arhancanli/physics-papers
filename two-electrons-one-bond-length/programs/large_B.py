# Section 7 (R >= 14), program B, certified; no code of large_A.py is used. Shared with A: the mathematics of the paper (Section 7) and the trial functions (file). Notation of the paper: u = r+s.
# Method: grid of squares of side 1/50 in (r, s), every bound taken at the worse corner; numpy arrays of intervals with outward rounding (+ - * / sqrt are correctly rounded by IEEE 754, then one step of nextafter); logarithms and exponentials occur
# only at grid points and come from tables made with ball arithmetic. Exact parts: rational moments. Exchange integrals: iterated integration over r_A and r_B, rational number times e^{-R}.
# usage: large_B.py large_ab.json 14 15       (R in units with 50 R integer)
import sys, json, math, resource, numpy as np
from fractions import Fraction as Fr
from flint import arb, fmpq, fmpq_poly, ctx
ctx.prec = 200; H = 50; KAP = Fr(1, 10); LM = 60; fac = [math.factorial(i) for i in range(300)]; B = lambda v: arb(fmpq(Fr(v).numerator, Fr(v).denominator))
dn = lambda x: np.nextafter(x, -np.inf); up = lambda x: np.nextafter(x, np.inf); FL = lambda x: float(dn(float(x.lower()))); FU = lambda x: float(up(float(x.upper())))      # floats below / above an arb
class I:
    """arrays of intervals"""
    __slots__ = ('l', 'h')
    def __init__(s, l, h): s.l, s.h = l, h
    def __add__(a, b): b = mk(b); return I(dn(a.l+b.l), up(a.h+b.h))
    __radd__ = __add__
    def __neg__(a): return I(-a.h, -a.l)
    def __sub__(a, b): return a+(-mk(b))
    def __rsub__(a, b): return mk(b)+(-a)
    def __mul__(a, b):
        b = mk(b)
        if np.all(a.l >= 0) and np.all(b.l >= 0): return I(np.maximum(dn(a.l*b.l), 0.), up(a.h*b.h))
        p = [a.l*b.l, a.l*b.h, a.h*b.l, a.h*b.h]; return I(dn(np.minimum.reduce(np.broadcast_arrays(*p))), up(np.maximum.reduce(np.broadcast_arrays(*p))))
    __rmul__ = __mul__
    def __truediv__(a, b): b = mk(b); assert np.all(b.l > 0); return a*I(np.maximum(dn(1/b.h), 0.), up(1/b.l))
    def __rtruediv__(a, b): return mk(b)/a
    def sqrt(a): return I(np.maximum(dn(np.sqrt(a.l)), 0.), up(np.sqrt(a.h)))
    def pos(a): return I(np.maximum(a.l, 0.), np.maximum(a.h, 0.))
    def mag(a): return I(np.zeros_like(a.l), np.maximum(abs(a.l), abs(a.h)))
def mk(x):
    if isinstance(x, I): return x
    if isinstance(x, Fr): return I(FL(B(x)), FU(B(x)))
    return I(x, x)                                                                # int or float: exact
def usum(v): assert len(v) < 4500 and v.min() >= 0; return float(v.sum())*(1+1e-12)     # at most 4500 terms >= 0: relative error of the sum below 5e-13
# ---- functions of (r, s): {n: {(i, j): c}} means sum c r^i s^j e^{-n KAP (r+s)}
def fadd(*F):
    o = {}
    for f in F:
        for n, P in f.items():
            q = o.setdefault(n, {})
            for k, c in P.items(): q[k] = q.get(k, Fr(0))+c
    return o
def fmul(f, g):
    o = {}
    for n, P in f.items():
        for m, Q in g.items():
            q = o.setdefault(n+m, {})
            for (i, j), c in P.items():
                for (k, l), d in Q.items(): q[i+k, j+l] = q.get((i+k, j+l), Fr(0))+c*d
    return o
def con(c, i=0, j=0): return {0: {(i, j): Fr(c)}}
def lin(c0, c1): return {0: {(0, 0): Fr(c0), (1, 0): Fr(c1), (0, 1): Fr(c1)}}      # c0 + c1 u
def theta(f):
    """(r d_r + s d_s) f"""
    return fadd(*[fadd({n: {k: c*(k[0]+k[1]) for k, c in P.items()}}, fmul({n: P}, lin(0, -n*KAP))) for n, P in f.items()])
def full(f): return sum((c*Fr(16*fac[i+2]*fac[j+2])/(2+n*KAP)**(i+j+6) for n, P in f.items() for (i, j), c in P.items()), Fr(0))
def beyond(f, U, w=16, e=2):
    """integral of f w r^e s^e e^{-2u} over u > U: r^I s^J on the line u: I! J!/(I+J+1)! u^(I+J+1); then int_U^inf u^m e^{-cu} du = m! e^{-cU}/c^{m+1} sum (cU)^k/k!"""
    t = arb(0)
    for n, P in f.items():
        c = 2+n*KAP; z = B(c*U); pw = [arb(1)]
        for k in range(1, 60): pw.append(pw[-1]*z/k)
        for (i, j), v in P.items(): i, j = i+e, j+e; m = i+j+1; t += B(v*w*Fr(fac[i]*fac[j], fac[m])*fac[m]/c**(m+1))*sum(pw[:m+1], arb(0))*(-z).exp()
    return t
def ell1(l, be):
    """e^{KAP r} (-f''/2 - (l+1) f'/r + l f/r + f') for f = (1 + be r) e^{-KAP r}: coefficients of 1, r; the term with 1/r must vanish"""
    F = fmpq_poly([1, fmpq(be.numerator, be.denominator)]); k = fmpq(1, 10); D = lambda p: p.derivative()-k*p; q = -(l+1)*D(F)+l*F; assert q[0] == 0, 'cusp'; o = -D(D(F))/2+D(F)+fmpq_poly([q[i+1] for i in range(q.degree())]); f = lambda v: Fr(int(v.p), int(v.q)); return [f(o[0]), f(o[1])]
d = json.load(open(sys.argv[1])); BE1, BE2 = Fr(3, 5), Fr(23, 30); CA, CB = Fr(d['a']['0,0,1']), Fr(d['b']['0,0,1']); assert CA > 0 and CB > 0
def prod(c, p, q): return {1: {(i, j): c*x*y for i, x in enumerate(p) for j, y in enumerate(q)}}
fa, fb = prod(CA, [1, BE1], [1, BE1]), prod(CB, [1, BE1], [1, BE2]); la = fadd(prod(CA, ell1(1, BE1), [1, BE1]), prod(CA, [1, BE1], ell1(1, BE1))); lb = fadd(prod(CB, ell1(1, BE1), [1, BE2]), prod(CB, [1, BE1], ell1(2, BE2)))
for f, k in ((fa, 'a'), (fb, 'b')): assert {'%d,%d,1' % ij: str(c) for ij, c in f[1].items()} == d[k], 'trial functions'
neg = lambda f: fmul(f, con(-1)); al, be = fadd(con(1), neg(la)), fadd(con(1), neg(lb)); sq = lambda f: fmul(f, f)
c6 = Fr(2, 3)*full(fmul(con(1, 2, 2), fadd(fa, fa, neg(fmul(fa, la))))); c8 = 2*full(fmul(con(1, 2, 4), fadd(fb, fb, neg(fmul(fb, lb)))))
def comb(c0, c1, t):
    """((c0 + c1 u) + t theta) applied to a and to b"""
    return [fadd(fmul(f, lin(c0, c1)), fmul(theta(f), con(t))) for f in (fa, fb)]
def nr(p, q, R): return (B(Fr(2, 3)*full(fmul(con(1, 2, 2), sq(p)))+2*full(fmul(con(1, 2, 4), sq(q)))/R**2)).sqrt()              # R^3 | Phi0 (V11 p/R^3 + (V12 q + ..)/R^4) |, all (r, s)
def no(p, q, R): return (B(Fr(2, 3))*beyond(fmul(con(1, 2, 2), sq(p)), R)+2*beyond(fmul(con(1, 2, 4), sq(q)), R)/B(R)**2).sqrt()       # the same, u > R only
# ---- grid
def cells(R, probe=None):
    """upper bounds (floats). inside (u < R', supremum over R' >= R): R'^6 int mean rho^2 (weights 1, (3-u)^2); int mean_{L>=3} 4 r^2 s^2 p^2 and int mean_{L>=2} 9 r^2 s^4 q^2/R'^2 for (p, q) = (a, b) and ((2-u+theta)a, same b). outside: six integrals"""
    NR = int(R*H); assert Fr(NR, H) == R; NT = 2*NR+8*H; NM = NR+NT+4; g = lambda n: n/float(H); X = I(np.maximum(dn(g(np.arange(NM+1))), 0.), up(g(np.arange(NM+1)))); X.l[0] = X.h[0] = 0.; at = lambda n: I(X.l[n], X.h[n]); Rf = at(NR)
    lg = [None]+[(arb(n)/H).log() for n in range(1, NM+1)]; LN = I(np.array([np.nan]+[FL(v) for v in lg[1:]]), np.array([np.nan]+[FU(v) for v in lg[1:]])); zl = [arb(0)]+[lg[n]*n/H for n in range(1, NM+1)]; ZL = I(np.array([FL(v) for v in zl]), np.array([FU(v) for v in zl])); ZL.l[0] = ZL.h[0] = 0.; ln = lambda n: I(LN.l[n], LN.h[n])
    ex = lambda c: [(-B(c)*n/H).exp() for n in range(NT+3)]; e2 = ex(2); pt = lambda n: arb(n)/H; Q2 = [e2[n]*(2*pt(n)**2+2*pt(n)+1) for n in range(NT+2)]; Q1 = [e2[n]*(2*pt(n)+1) for n in range(NT+2)]; m2 = np.array([FU(p-q) for p, q in zip(Q2, Q2[1:])]); m1 = np.array([FU(p-q) for p, q in zip(Q1, Q1[1:])]); ek = ex(KAP); EK = I(np.array([FL(v) for v in ek]), np.array([FU(v) for v in ek]))
    # b2(t) = ln((R+t)/|R-t|)/(2Rt) on the cell [n, n+1]/50: increasing for t < R, decreasing for t > R, >= 1/R^2 for t < R. On the two cells that touch R: MEAN over the cell with the weight t^2 e^{-2t} (its largest and smallest value differ by a factor below 1.05)
    b2 = lambda n: (lg[NR+n]-lg[abs(NR-n)])/(2*B(R)*arb(n)/H); top = arb('1.05')*((2*B(R)+arb(1)/H).log()+1-lg[1])/(2*B(R)*(B(R)-arb(1)/H)); assert max((2*arb(1)/H).exp(), (B(R)/(B(R)-arb(1)/H))**2, key=float) < arb('1.05'); r2 = 1/B(R)**2
    B2l = np.array([FL(r2 if n == 0 else b2(n) if n+1 <= NR else b2(n+1)) for n in range(NT)]); B2h = np.array([FU(top if n in (NR-1, NR) else b2(n+1) if n < NR else b2(n)) for n in range(NT)])
    def L_(n0, n1):
        """range of z ln|z| for z in [n0, n1]/50 (odd function, increasing for |z| > 1/e; 18/50 < 1/e < 19/50)"""
        v = lambda n: I(np.where(n >= 0, ZL.l[abs(n)], -ZL.h[abs(n)]), np.where(n >= 0, ZL.h[abs(n)], -ZL.l[abs(n)])); p, q = v(n0), v(n1); lo, hi = np.minimum(p.l, q.l), np.maximum(p.h, q.h); return I(np.where((n0 <= 18) & (n1 >= 19), np.minimum(lo, -.36788), lo), np.where((n0 <= -19) & (n1 >= -18), np.maximum(hi, .36788), hi))
    def mI2(i, j):
        """upper bound of the angular mean of I^2 on the cells (i, j); i, j integer arrays; terms with b2 or ln s: means over the cell"""
        r0, r1, s0, s1 = at(i), at(i+1), at(j), at(j+1); inf = np.full(len(i), np.inf); MR = lambda n: at(np.maximum(NR, n)); x1l, x1h, y1l, y1h = (1/MR(i+1)).l, (1/MR(i)).h, (1/MR(j+1)).l, (1/MR(j)).h
        # mean of 1/r12^2 = [L(t+r) - L(t-r)]_{t=|R-s|}^{R+s}/(4Rrs); for a coordinate q < 1/5: <= (ln(R+p+q)+1-ln q)/(2Rp), with the mean of -ln q <= -ln h + .35 on the first cell (weight q^2 e^{-2q}: e^{2h}/3 < .35)
        dl, dh = np.minimum(abs(NR-j), abs(NR-j-1)), np.maximum(abs(NR-j), abs(NR-j-1)); num = L_(NR+j+i, NR+j+i+2)-L_(NR+j-i-1, NR+j+1-i)-L_(dl+i, dh+i+1)+L_(dl-i-1, dh-i); thin = np.minimum(i, j) < 10; p, q = np.maximum(i, j), np.minimum(i, j); assert (p >= NR-12)[thin].all()
        mq = I(np.zeros(len(i)), np.where(q == 0, up(-LN.l[1]+.3501), -LN.l[np.maximum(q, 1)])); ft = (ln(NR+p+q+2)+1+mq)/(2*Rf*at(np.maximum(p, 1))); fn = num.pos()/(4*Rf*at(np.maximum(i, 1))*at(np.maximum(j, 1))); fh = np.where(thin, ft.h, fn.h)
        def cases(p, q):
            """distance p from A or B with the other proton at distance R, q the other electron: t in [|R-p|, R+p] has density t/(2Rp). Possible: q < |R-p| ; q > R+p ; between"""
            a0, a1 = np.minimum(abs(NR-p), abs(NR-p-1)), np.maximum(abs(NR-p), abs(NR-p-1)); return a0, a1, q < a1, q+1 > NR+p, (q+1 >= a0) & (q <= NR+p+1)
        a0, a1, k1, k2, k3 = cases(i, j); ok = (i > 0) & (j > 0); jj, ii = np.maximum(j, 1), np.maximum(i, 1)
        z = ((s1*s1-at(a0)*at(a0)).pos()/(2*at(jj))+(Rf+r1-s0).pos())/(2*Rf*at(ii)); md = np.maximum.reduce([np.where(k1, x1h, 0), np.where(k2, np.where(j > 0, (1/at(jj)).h, inf), 0), np.where(k3, np.where(ok, z.h, inf), 0)]); md = np.minimum(md, (1/at(np.maximum(NR, np.maximum(i, j)))).h)       # also <= 1/max(R, r, s)
        def low(p, q):
            """lower bound of the mean of (1/t)(1/max(t, q)), t as above"""
            a0, a1, k1, k2, k3 = cases(p, q); p1, q1 = at(p+1), at(q+1); qq = np.maximum(q, 1); u = (1-at(a1)/at(qq)).pos(); v = (ln(NR+p)-ln(q+1)).pos(); z = (I(np.where(q > 0, u.l, 0), u.h)+v)/(2*Rf*p1); return np.minimum.reduce([np.where(k1, B2l[p], inf), np.where(k2, (1/(MR(p+1)*q1)).l, inf), np.where(k3, z.l, inf)])
        c = (2/Rf); posi = I(0., FU(r2))+I(0., B2h[i])+I(0., B2h[j])+I(0., fh)+c*I(np.zeros(len(i)), md)+2*I(0*x1h, x1h)*I(0*y1h, y1h); sub = c*(I(x1l, x1l)+I(y1l, y1l))+2*(I(*[low(i, j)]*2)+I(*[low(j, i)]*2)); return np.maximum(up(posi.h-sub.l), 0.)
    if probe: return mI2(*probe), m2
    ins = np.zeros(6); out = np.zeros(6); s23 = mk(Fr(2, 3)).sqrt(); K1 = 1+KAP; ca, cb, b1, b2_, k1_ = map(mk, (CA, CB, BE1, BE2, K1)); R3, R4 = Rf*Rf*Rf, Rf*Rf*Rf*Rf
    for i in range(NT):
        j = np.arange(NT-i); w = up(m2[i]*m2[j]); w1 = up(up(m1[i]*m1[j])/480.); ia = np.full(len(j), i); r0, r1, s0, s1 = at(i), at(i+1), at(j), at(j+1); r, s = I(r0.l, r1.h), I(s0.l, s1.h); u = r+s; x = I(EK.l[i+j+2], EK.h[i+j])
        F1, G1, G2 = 1+b1*r, 1+b1*s, 1+b2_*s; a, b = ca*F1*G1*x, cb*F1*G2*x; pa = (ca*x*((2-k1_*u)*F1*G1+b1*r*G1+b1*s*F1)).mag(); pb = (cb*x*((2-k1_*u)*F1*G2+b1*r*G2+b2_*s*F1)).mag(); rs2 = r1*r1*s1*s1; p3, p4 = 4*rs2, 9*rs2*s1*s1; u1 = r1+s1
        # inside: L-th term of the mean: ((u^(2L+2)-|r-s|^(2L+2))/(2rs) - (2L+2)(r^2L+s^2L))/((2L+1)(2L+2)) R'^(-2L-2), increasing in r and s; R' = max(R, u)
        Re = at(np.maximum(NR, i+j)); um, vm, rr, ss = at(i+j+2)/Re, at(abs(i-j))/Re, r1/Re, s1/Re; um2, vm2, r2_, s2_ = um*um, vm*vm, rr*rr, ss*ss; t, tv, pr, ps = um2*um2, vm2*vm2, r2_, s2_; dv = 2*rr*ss; S = I(np.zeros(len(j)), np.zeros(len(j))); S2 = S3 = None
        T = []
        for L in range(2, LM+1): t, tv, pr, ps = t*um2, tv*vm2, pr*r2_, ps*s2_; T.append((((t-tv)/dv-(2*L+2)*(pr+ps))/float((2*L+1)*(2*L+2))).pos())
        for v in T[2:]: S = S+v
        S4 = S; S3 = S4+T[1]; S2 = S3+T[0]; ta = np.minimum(1., (t*um2).h); iR = 1/(Re*Re); R6 = Re*Re*Re*Re*Re*Re                      # tail L > 60: <= (u/R')^124/(2rs 4 LM), times 16 r^2 s^2: 16 r s/480
        W, W1 = I(0*w, w), I(0*w, up(w1*ta)); wt = I(0*w, np.maximum(abs((u1-3).h), abs((r0+s0-3).l)))
        z4 = R6*(S4*iR*W+W1); z3 = S3*iR*W+W1; z2 = (S2*iR*W+W1)*iR; ins += [usum(v.h) for v in (z4, z4*wt*wt, z3*p3*a*a, z2*p4*b*b, z3*p3*pa*pa, z2*p4*pb*pb)]
        o = np.nonzero(i+j+2 > NR)[0]
        if len(o):
            q = lambda v: I(v.l[o], v.h[o]) if np.ndim(v.l) else v; M = mI2(ia[o], j[o]); M = I(M, M); s1o, u1o, Wo = q(s1), q(u1), q(W); v3 = s23*r1*s1o/R3; v4 = (r1*r1*s1o*s1o*s1o*s1o+r1*r1*r1*r1*s1o*s1o).sqrt()/R4; rh = M.sqrt()+v3+v4; rh = rh*rh; m = k1_*u1o-2; m = m*m; A3, A4 = M*q(p3)*q(a)*q(a), M*q(p4)*q(b)*q(b); u3 = u1o-3
            out += [usum((v*Wo).h) for v in (rh, rh*u3*u3, A3, A4, A3*m, A4*m)]
    # u > 2R+8. inside (R' >= u): the sums over L are at most 1/16 (L >= 4), 1/8 (L >= 2), so mean <= 1/(32 rs), 1/(16 rs), times 16 r^2 s^2; |(2-u+theta)a| <= (11u/10-2)a, <= (11/10) u a. outside: below 1e-11 (paper, Section 7.3)
    U = Fr(NT, H); u8 = con(1)
    for _ in range(8): u8 = fmul(u8, lin(0, 1))
    z = beyond(u8, U, Fr(1, 2), 1); k2 = sq(lin(0, K1)); add = [z, z, beyond(fmul(con(4, 2, 2), sq(fa)), U, 1, 1), beyond(fmul(con(9, 2, 4), sq(fb)), U, 1, 1), beyond(fmul(fmul(con(4, 2, 2), sq(fa)), k2), U, 1, 1), beyond(fmul(fmul(con(9, 2, 4), sq(fb)), k2), U, 1, 1)]
    ins = [FU(arb(v)*arb('1.0000001')+w) for v, w in zip(ins, add)]; out = [FU(arb(v)*arb('1.0000001')+arb('1e-11')) for v in out]; return [arb(v) for v in ins], [arb(v) for v in out], [float(v) for v in add]
# ---- exchange integrals E(i,j) = (1/pi) int e^{-rA-rB} rA^i rB^j d^3x = (2/R) int int rA^{i+1} rB^{j+1} e^{-rA-rB}: first over rB from |R-rA| to R+rA (G(z) = sum (j+1)!/k! z^k), then over rA
def Eint(R, i, j):
    q = lambda v: fmpq(Fr(v).numerator, Fr(v).denominator); G = fmpq_poly([fmpq(fac[j+1], fac[k]) for k in range(j+2)]); t = fmpq_poly([0, 1])**(i+1); Rq = q(R); a = t*G(fmpq_poly([Rq, -1])); ia = a.integral()(Rq); lap = lambda p: sum((p[k]*fmpq(fac[k], 2**(k+1)) for k in range(p.degree()+1)), fmpq(0))
    return arb(2*(ia+lap(fmpq_poly([Rq, 1])**(i+1)*G)-lap(t*G(fmpq_poly([Rq, 1]))))/Rq)*(-B(R)).exp()
def run(R):
    ins, o, add = cells(R); Rb = B(R); R3, R6 = Rb**3, Rb**6; EV = {}; E = lambda i, j: EV.setdefault((i, j), None) or EV.__setitem__((i, j), Eint(R, i, j)) or EV[i, j]; assert (E(0, 0)-(-Rb).exp()*(1+Rb+Rb**2/3)).contains(0)          # overlap of two 1s functions
    def pot(i, j):
        """sup of the potential of e^{-rA-rB} rA^i rB^j/pi: density <= m, integral M: at most that of a ball, 2 pi m (3M/(4 pi m))^{2/3}"""
        assert i+j <= R; n = i+j; m = Rb**n*(-Rb).exp()/arb.pi()*(B(Fr(i, n)**i*Fr(j, n)**j) if n else 1); return 2*arb.pi()*m*((3*E(i, j)/(4*arb.pi()*m)).root(3))**2
    PT = {}; pt = lambda i, j: PT[i, j] if (i, j) in PT else PT.setdefault((i, j), pot(i, j))
    # inside and outside norms, times R^3
    sr = lambda k: B(Fr(24, 25)*full(fmul(con(1, 4, 4), sq(k)))/R**6).sqrt(); h3, h4 = comb(2, -1, 1); iW = sr(fa)+ins[2].sqrt()+2*ins[3].sqrt(); iZ = sr(h3)+ins[4].sqrt()+2*ins[5].sqrt()
    A3, A4 = [fadd(fmul(f, lin(3, -1)), theta(f)) for f in (al, be)]; dW, dZ = nr(al, be, R), nr(A3, A4, R); Win, Zin = (dW**2+ins[0]).sqrt()+iW, (dZ**2+ins[1]).sqrt()+iZ; oi = lambda k: o[k].sqrt()+2*o[k+1].sqrt()/Rb
    Wo, Zo = R3*o[0].sqrt()+no(al, be, R)+oi(2), R3*o[1].sqrt()+no(A3, A4, R)+oi(4); W, Z = (Win**2+Wo**2).sqrt(), (Zin**2+Zo**2).sqrt(); f_ = lambda *v: tuple(float(x) for x in v)
    print('W: d %.4e rho %.4e Ig %.4e out %.4e = %.4e | Z: d %.4e rho %.4e Ih %.4e out %.4e = %.4e' % f_(dW, ins[0].sqrt(), iW, Wo, W, dZ, ins[1].sqrt(), iZ, Zo, Z))
    rs, zs = (2*W*W+4*W*Wo).sqrt(), (2*Z*Z+4*Z*Zo).sqrt(); T1 = 2*R3*o[0].sqrt()*no(*comb(4, -2, 1), R); Ig = (iW**2+oi(2)**2).sqrt(); T2 = Ig*nr(*comb(3, -2, 2), R)
    # exchange: |V11| <= 2rs, |V12| <= 3rs^2, e^{-KAP u} <= 1, coefficients in absolute value
    def hat(f, g, mt):
        o = {}
        for h, c, (a, b), tw in ((f, 2/R**3, (1, 1), False), (g, 3/R**4, (1, 2), True)):
            if mt: h = fadd(theta(h), neg(h))
            for n, P in h.items():
                for (i, j), v in P.items():
                    o[i+a, j+b] = o.get((i+a, j+b), Fr(0))+abs(v)*c
                    if tw: o[j+b, i+a] = o.get((j+b, i+a), Fr(0))+abs(v)*c
        return o
    g, Eg, L, EL = hat(fa, fb, 0), hat(fa, fb, 1), hat(la, lb, 0), hat(la, lb, 1); g1 = dict(g); g1[0, 0] = g1.get((0, 0), Fr(0))+1; deg = 1+2*max(i+j for P in (g1, Eg, L, EL) for i, j in P); assert 12+deg <= 2*R, 'R^6 times the exchange terms must decrease'
    def exch(terms, withI):
        """(1/pi^2) int int e^{-(r1A+r1B+r2A+r2B)} P(r1A, r2B) Q(r2A, r1B) (c0 + c1 (sum of the four distances)) (1/R+1/r1B+1/r2A+1/r12, or 1); c0 < 0 is not used for 1/r12"""
        t = arb(0)
        for P, Q, c0, c1 in terms:
            for (i, j), v in P.items():
                for (k, l), w in Q.items():
                    for (a, b, c, d_, z) in [(i, l, k, j, c0)]+([(i+1, l, k, j, c1), (i, l+1, k, j, c1), (i, l, k+1, j, c1), (i, l, k, j+1, c1)] if c1 else []):
                        q = B(v*w*z); e1, e2 = E(a, b), E(c, d_)
                        if not withI: t += q*e1*e2; continue
                        t += q*(e1*e2/Rb+E(a, b-1)*e2+e1*E(c-1, d_)); t += q*e1*pt(c, d_) if z > 0 else 0
        return t
    T3 = R6*(exch([(g1, g1, -5, 1), (g1, Eg, 1, 0), (Eg, g1, 1, 0)], True)+exch([(L, g1, -6, 1), (L, Eg, 1, 0), (EL, g1, 1, 0)], False)); SX = exch([(g1, g1, 1, 0)], False); NS = 2*exch([(g1, g1, 3, 1), (g1, Eg, 1, 0)], False); XX = exch([(g1, g1, 1, 0)], True)+exch([(L, g1, 1, 0)], False)
    gam = B(Fr(22, 100)-1/R-Fr(3, 2)/R**2); J = (-2*Rb).exp()*(Rb**2/6+3*Rb/4); C6, C8 = B(c6), B(c8); rest = 2*o[0].sqrt()*no(fa, fb, R)/R3+Ig*nr(fa, fb, R)/R6+XX+J; assert C6/R6 > rest, 'E < -1'
    A0 = (C6/R6+C8/Rb**8+rest)/(1-SX); w = rs/R3/(2-2*SX).sqrt(); hb = gam/2-w; x = (gam*A0+w*w)/(hb+(hb*hb-gam*A0-w*w).sqrt()); big = 2*hb-x                  # x = A0 + (w+x)^2/gam: x^2 - 2 hb x + gam A0 + w^2 = 0
    assert big > 1/Rb+3/Rb**2 and x > 0, 'second root'
    gg = nr(fa, fb, R)**2/R6; rE = rs+R3*x*(2*(1+gg+SX)).sqrt(); zE = zs+R3*x*2*(B(Fr(3, 2)).sqrt()+nr(h3, h4, R)/R3); best = min((arb(n)/(200-n)/gam+(arb(200)/n-1+x+x*40000/arb(n*(200-n)))/gam**2 for n in range(10, 120)), key=lambda v: float(v.upper()))
    T4, T5, T6 = rE*zE/gam, best*rE**2/2, R6*x*(8*gg+NS); tot = T1+T2+T3+T4+T5+T6
    print('subtractions: %.4f %.4f %.4f %.4f %.4f %.1e total %.4f ; c6 %.7f c8 %.5f x %.4e gap %.5f ; u > 2R+8 inside at most %.0e ; mem %.0f MB' % (*f_(T1, T2, T3, T4, T5, T6, tot, C6, C8, x, gam), max(add), resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6), flush=True); return tot, x
if __name__ == '__main__':
    LR = [Fr(v) for v in sys.argv[2:]]; good = True; V = []
    for R in LR:
        try: V.append(run(R))
        except AssertionError as e: print('  R = %s: condition not satisfied (%s)' % (R, e)); good = False; break
    for i, (tot, x) in enumerate(V):
        m = 6*B(c6)+(8*B(c8)/B(LR[i+1])**2 if i+1 < len(LR) else 0); ok = bool(m > tot); good &= ok; print('  R from %s: main >= %.4f, subtractions <= %.4f, -1-E(R) <= %.4e %s' % (LR[i], FL(m), FU(tot), FU(x), 'OK' if ok else 'FAIL'))
    good &= len(V) == len(LR) and (LR[0] != 14 or bool(V[0][1] < arb('1.3e-6'))); print("RESULT large B, enclosure: E'(R) > 0 for all R >= %s : %s" % (LR[0], 'OK' if good else 'FAIL'))
