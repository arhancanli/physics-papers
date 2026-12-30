# Section 7 (R >= 14), program A: all constants (rational moments, balls). Every negative term is multiplied by R^6 and bounded by a function that does not increase in R.
import sys, json, resource, math, itertools
from fractions import Fraction as Fr
from flint import arb, fmpq, ctx
ctx.prec = 160
q = lambda v: fmpq(Fr(v).numerator, Fr(v).denominator); B = lambda v: arb(v)
fac = [math.factorial(i) for i in range(400)]
# ---- functions r^i s^j e^{-n KAP (r+s)}: dict (i, j, n) -> Fraction
KAP = Fr(1, 10)
def add(*P):
    o = {}
    for p in P:
        for k, v in p.items(): o[k] = o.get(k, Fr(0))+v
    return {k: v for k, v in o.items() if v}
def mul(p, w):
    if not isinstance(w, dict): return {k: v*w for k, v in p.items()}
    o = {}
    for k, v in p.items():
        for l, z in w.items(): m = tuple(x+y for x, y in zip(k, l)); o[m] = o.get(m, Fr(0))+v*z
    return {k: v for k, v in o.items() if v}
def ab(p): return {k: abs(v) for k, v in p.items()}
def sw(p): return {(j, i, n): v for (i, j, n), v in p.items()}
ONE = {(0, 0, 0): Fr(1)}; U = {(1, 0, 0): Fr(1), (0, 1, 0): Fr(1)}; CON = lambda c: {(0, 0, 0): Fr(c)}
def mono(i, j, c=1): return {(i, j, 0): Fr(c)}
def theta(p):
    """(r d_r + s d_s) p"""
    return add({k: v*(k[0]+k[1]) for k, v in p.items()}, *[mul({k: v}, mul(U, -k[2]*KAP)) for k, v in p.items() if k[2]])
def Lrad(l, p, var):
    """L_l f = -f''/2 - (l+1) f'/r + l f/r + f' in the variable var; with the factor e^{-nu r}, nu = n KAP: L_l P + nu P' - nu^2 P/2 + (l+1) nu P/r - nu P"""
    o = {}
    for k, v in p.items():
        n = k[var]; nu = k[2]*KAP
        def put(m, c):
            if c: kk = list(k); kk[var] = m; kk = tuple(kk); o[kk] = o.get(kk, Fr(0))+v*c
        put(n-2, Fr(-n*(n-1), 2)-(l+1)*n); put(n-1, l+n+nu*n+(l+1)*nu); put(n, -nu*nu/2-nu)
    o = {k: v for k, v in o.items() if v}; assert all(min(k) >= 0 for k in o), 'cusp'; return o
def ell(p, l1, l2): return add(Lrad(l1, p, 0), Lrad(l2, p, 1))
def full(p): return sum((v*Fr(16*fac[i+2]*fac[j+2])/(2+n*KAP)**(i+j+6) for (i, j, n), v in p.items()), Fr(0))
# ---- radial integrals over u = r+s < R or > R: int 16 r^(i+2) s^(j+2) e^(-2u) = 16 (i+2)!(j+2)!/(i+j+5)! int u^(i+j+5) e^(-2u)
_g = {}; _l = {}
def upper(n, R, c=Fr(2)):
    """int_R^inf u^n e^{-c u} du"""
    if (n, R, c) not in _g:
        x = B(q(c*R)); t = arb(1); s = arb(1)
        for k in range(1, n+1): t = t*x/k; s += t
        _g[n, R, c] = s*(-x).exp()*fac[n]/B(q(c))**(n+1)
    return _g[n, R, c]
def lower(n, R, c=Fr(2)):
    """int_0^R u^n e^{-c u} du, series without cancellation"""
    if (n, R, c) not in _l:
        x = B(q(c*R)); t = arb(1)/(n+1); s = t; k = 0
        while float(t) > 1e-40*float(s) or k < 2*float(x): k += 1; t = t*x/(n+1+k); s += t
        s += t*3*arb(0).union(arb(1)); _l[n, R, c] = s*x**(n+1)*(-x).exp()/B(q(c))**(n+1)
    return _l[n, R, c]
def cf(i, j, v): return B(q(v*Fr(16*fac[i+2]*fac[j+2], fac[i+j+5])))
def part(p, R, side):
    f = lower if side == 'in' else upper; return sum((cf(i, j, v)*f(i+j+5, R, 2+n*KAP) for (i, j, n), v in p.items()), arb(0))
def cll(l, m): return Fr(fac[2*(l+m)], fac[2*l+1]*fac[2*m+1])
LMAX = 60
def series_in(w, R, Lmin, extra):
    """sup over R' >= R of R'^6 int_{u<R'} mean( (sum of the multipoles l+l' >= Lmin)^2 ) w dmu / R'^extra ; w >= 0. For fixed (r, s) the integrand decreases in R' once R' > u: u < R: value at R; u > R: value at R' = u"""
    tot = arb(0); n6 = 6-extra; Rb = B(q(R)); assert n6-2*Lmin-2 <= 0
    for L in range(Lmin, LMAX+1):
        e = n6-2*L-2
        for l in range(1, L):
            c = cll(l, L-l)
            for (i, j, n), v in w.items(): x = cf(i+2*l, j+2*(L-l), v*c); N = i+j+2*L+5; tot += x*(lower(N, R, 2+n*KAP)*Rb**e+upper(N+e, R, 2+n*KAP))
    # L > LMAX: sum_l c r^2l s^2l' <= u^(2L+2)/(2 r s (2L+1)(2L+2)), (u/R')^(2L+2) <= (u/R')^m, m = 2 LMAX + 4, sum_L 1/((2L+1)(2L+2)) <= 1/(4 LMAX)
    m = 2*LMAX+4; val = arb(0)
    for (i, j, n), v in ab(w).items(): c = B(q(v*Fr(16*fac[i+1]*fac[j+1], fac[i+j+3]))); val += c*(lower(i+j+3+m, R)*Rb**(n6-m)+upper(i+j+3+n6, R))
    val = val/(8*LMAX); return tot+val*arb(0).union(arb(1)), float(val)
# ---- outside region u > R: angular mean of I^2 in closed form, boxes in (u, v), v = r - s >= 0
def xl(z):
    """z ln z for z >= 0, also when the ball touches 0 (minimum -1/e)"""
    if z > arb('1e-12'): return z*z.log()
    hi = arb(max(float(z.upper()), 1e-9)); return arb('-0.3679').union(arb(0) if hi < 1 else hi*hi.log())
def un(L):
    o = L[0]
    for w in L[1:]: o = o.union(w)
    return o
def sg(z): return 1 if z > 0 else -1 if z < 0 else arb(-1).union(arb(1))
def Lz(z): return sg(z)*xl(abs(z))
def mean2(r, s, Rb):
    """enclosure of the angular mean of I^2; r, s balls, r away from R"""
    mb = lambda t: un(([1/Rb] if not t > Rb else [])+([1/t] if not t < Rb else []))
    def mb2(t): d = abs(Rb-t); d = d if d > 0 else d.upper().union(arb('1e-30')); return ((Rb+t)/d).log()/(2*Rb*t)
    f = (Lz(Rb+s+r)-Lz(Rb+s-r)-Lz(abs(Rb-s)+r)+Lz(abs(Rb-s)-r))/(4*Rb*r*s)
    def md(r, s):
        d = abs(Rb-r); L = []
        if not s > d: L.append(mb(r))
        if not s < Rb+r: L.append(1/s)
        if not (s < d or s > Rb+r): L.append(((s*s-d*d)/(2*s)+(Rb+r-s))/(2*Rb*r))
        return un(L)
    def mbd(r, s):
        d = abs(Rb-r); L = []
        if not s > d: L.append(((Rb+r)/d).log()/(2*Rb*r))
        if not s < Rb+r: L.append((Rb+r-d)/(2*Rb*r*s))
        if not (s < d or s > Rb+r): L.append(((s-d)/s+((Rb+r)/s).log())/(2*Rb*r))
        return un(L)
    return 1/Rb**2+mb2(r)+mb2(s)+f-2/Rb*(mb(r)+mb(s))+2/Rb*md(r, s)+2*mb(r)*mb(s)-2*mbd(r, s)-2*mbd(s, r)
def ev(p, r, s): x = (-B(q(KAP))*(r+s)).exp(); return sum((B(q(v))*r**i*s**j*x**n for (i, j, n), v in p.items()), arb(0))
def outside(R, polys, h0=Fr(1, 20)):
    """upper bounds. ('I', p): int_{u>R} mean(I^2) p dmu ; ('rho', p): int_{u>R} (sqrt mean I^2 + sqrt(2/3) r s/R^3 + sqrt(r^2 s^4 + r^4 s^2)/R^4)^2 p dmu.  p symmetric or already symmetrized, p >= 0"""
    Rb = B(q(R)); res = [0.]*len(polys); u0 = Fr(R); nb = 0; end = 2*R+8
    while u0 < end:
        hu = h0 if u0 < R+4 else 4*h0; ub = B(q(u0)).union(B(q(u0+hu))); eu = (-2*B(q(u0))).exp()*(1-(-2*B(q(hu))).exp())/2; v0 = Fr(0)
        while v0 < u0+hu:
            hv = hu; vb = B(q(v0)).union(B(q(v0+hv))); r = (ub+vb)/2; s = (ub-vb)/2; v0 += hv; nb += 1; sup = s.upper()
            if float(sup) <= 0: continue
            strip = float(s.lower()) < .15; near = float(abs(Rb-r).lower()) < .15
            sb = arb(sup) if strip else s
            wt = [ev(ab(p) if strip else p, r, arb(0).union(sb) if strip else s) for _, p in polys]; base = (16*r*r*sb*sb*eu*B(q(hv))).upper()                       # dr ds = du dv/2, both signs of v
            if strip or near:
                lr = (((2*Rb+30)).log()+3-(B(q(hv+hu))/2).log())/(2*Rb*r)            # mean of (1/(2Rr)) ln((R+r)/|R-r|) over a box of r-length >= hv/2 .. (hu+hv)/2 near r = R
                if not near: lr = ((Rb+r)/abs(Rb-r)).log()/(2*Rb*r)
                f = ((Rb+r+sb).log()+arb('1.2')*(1+abs(sb.log())))/(2*(Rb-sb)*r) if strip else (Lz(Rb+s+r)-Lz(Rb+s-r)-Lz(abs(Rb-s)+r)+Lz(abs(Rb-s)-r))/(4*Rb*r*s)
                sm = arb(1)/Rb**2*4 if float(sup) < float(R)/2 else ((Rb+s)/arb(max(float(abs(Rb-s).lower()), 1e-30))).log()/(2*Rb*s)      # mean 1/|Re+y|^2 <= 4/R^2 for s <= R/2
                m = 4*(1/Rb**2+lr+sm+f)
            else: m = mean2(r, s, Rb)
            m = arb(max(0., float(m.upper()))); v3 = (arb(2)/3).sqrt()*r*sb/Rb**3; v4 = (r*r*sb**4+r**4*sb*sb).sqrt()/Rb**4; mr = (m.sqrt()+v3+v4)**2
            for k, (kind, p) in enumerate(polys): res[k] += float(((m if kind == 'I' else mr)*wt[k]*base).upper())*(1+1e-12)
        u0 += hu
    return [v+1e-11 for v in res], nb                                                # u > 2R+8 is not in the boxes: see the end of Section 7.3
def shape(l1, l2, wpow):
    """c (1 + b1 r)(1 + b2 s) e^{-KAP u}, b_i = KAP + l_i/(l_i+1) (cusp), c rational near the minimum of int r^.. s^.. (1 - ell a)^2"""
    p = {(0, 0, 1): Fr(1)}; p = mul(p, {(0, 0, 0): Fr(1), (1, 0, 0): KAP+Fr(l1, l1+1)}); p = mul(p, {(0, 0, 0): Fr(1), (0, 1, 0): KAP+Fr(l2, l2+1)}); e = ell(p, l1, l2); w = mono(*wpow)
    return mul(p, Fr(round(float(full(mul(e, w))/full(mul(mul(e, e), w)))*2**14), 2**14))
# ---- exchange integrals: E(i,j) = (1/pi) int e^{-rA-rB} rA^i rB^j d^3x (i, j >= -1) = (2/R) int int rA^{i+1} rB^{j+1} e^{-rA-rB} drA drB
_e = {}
def E(i, j, R):
    if (i, j) in _e: return _e[i, j]
    n, m = i+1, j+1; tot = arb(0); Rb = B(q(R))                                     # rA = (sg+dl)/2, rB = (sg-dl)/2, |dl| <= R <= sg, drA drB = dsg ddl/2
    co = {}
    for a in range(n+1):
        for b in range(m+1): k = a+b; co[k] = co.get(k, 0)+math.comb(n, a)*math.comb(m, b)*(-1)**b
    for k, c in co.items():
        if k % 2 or not c: continue
        N = n+m-k; g = sum((arb(fac[N])/fac[l]*Rb**l for l in range(N+1)), arb(0))*(-Rb).exp()      # int_R^inf sg^N e^-sg
        tot += c*g*2*Rb**(k+1)/(k+1)
    _e[i, j] = tot/arb(2)**(n+m+1)*2/Rb; return _e[i, j]
_p = {}
def pot(i, j, R):
    """sup over y of (1/pi) int e^{-rA-rB} rA^i rB^j / |x-y| dx <= (3/2)(4 pi/3)^(1/3) m^(1/3) M^(2/3), m = sup of the density, M = its integral"""
    if (i, j) not in _p:
        assert i+j <= R; Rb = B(q(R)); m = Rb**(i+j)*(-Rb).exp()/arb.pi()*(arb(q(Fr(i, i+j)**i*Fr(j, i+j)**j)) if i+j else 1); _p[i, j] = arb(3)/2*(4*arb.pi()/3).root(3)*m.root(3)*(E(i, j, R)**2).root(3)
    return _p[i, j]
def four(p, swapped):
    """polynomial in (r, s) -> polynomial in (r1A, r1B, r2A, r2B): r = r1A, s = r2B, or after the exchange r = r2A, s = r1B"""
    assert all(v > 0 or k[:2] == (0, 0) for k, v in p.items()); o = {}               # e^{-n KAP u} <= 1
    for (i, j, n), v in p.items(): k = (0, j, i, 0) if swapped else (i, 0, 0, j); o[k] = o.get(k, Fr(0))+v
    return o
def mul4(*P):
    o = {(0, 0, 0, 0): Fr(1)}
    for p in P:
        n = {}
        for k, v in o.items():
            for l, w in p.items(): z = tuple(x+y for x, y in zip(k, l)); n[z] = n.get(z, Fr(0))+v*w
        o = n
    return o
def add4(*P):
    o = {}
    for p in P:
        for k, v in p.items(): o[k] = o.get(k, Fr(0))+v
    return o
def exch(p, R, withI):
    """(1/pi^2) int int e^{-(all four distances)} p * (1/R + 1/r1B + 1/r2A + 1/r12 or 1); p >= 0 on the domain; for 1/r12 only the positive coefficients are used"""
    t = arb(0); Rb = B(q(R)); top = 0
    for (a, b, c, d), v in p.items():
        w = B(q(v)); top = max(top, a+b+c+d)
        if not withI: t += w*E(a, b, R)*E(c, d, R); continue
        t += w*(E(a, b, R)*E(c, d, R)/Rb+E(a, b-1, R)*E(c, d, R)+E(a, b, R)*E(c-1, d, R))
        if v > 0: t += w*E(a, b, R)*pot(c, d, R)
    exch.top = top; return t
def run(R, name=None, show=True):
    _e.clear(); _p.clear(); _g.clear(); _l.clear(); Rb = B(q(R)); R6 = Rb**6; S = lambda f, *z: print(f % tuple(float(v) for v in z)) if show else None
    a = shape(1, 1, (2, 2)); b = shape(1, 2, (2, 4)); la, lb = ell(a, 1, 1), ell(b, 1, 2); al = add(ONE, mul(la, -1)); be = add(ONE, mul(lb, -1)); sq = lambda p: mul(p, p)
    c6 = Fr(2, 3)*(2*full(mul(a, mono(2, 2)))-full(mul(mul(a, la), mono(2, 2)))); c8 = 2*(2*full(mul(b, mono(2, 4)))-full(mul(mul(b, lb), mono(2, 4))))
    if name: json.dump({'a': {'%d,%d,%d' % k: str(v) for k, v in a.items()}, 'b': {'%d,%d,%d' % k: str(v) for k, v in b.items()}, 'c6': str(c6), 'c8': str(c8)}, open(name, 'w'))
    th = lambda p, c: add(mul(p, add(CON(c), mul(U, -1))), theta(p)); A3, A4, h3, h4 = th(al, 3), th(be, 3), th(a, 2), th(b, 2); q3, q4 = mono(2, 2), mono(2, 4)
    sym = lambda p: mul(add(p, sw(p)), Fr(1, 2)); w2 = sq(add(CON(3), mul(U, -1)))
    # inside norms, all times R^3 (squares times R^6), uniform for R' >= R
    dn = lambda p3, p4: Fr(2, 3)*full(mul(sq(p3), q3))+2*full(mul(sq(p4), q4))/R**2
    rW, t1 = series_in(ONE, R, 4, 0); rZ, t2 = series_in(w2, R, 4, 0)
    ip = lambda p3, p4: B(q(Fr(24, 25)*full(mul(sq(p3), mono(4, 4)))/R**6)).sqrt()+series_in(mul(sq(p3), mono(2, 2, 4)), R, 3, 6)[0].sqrt()+2*series_in(mul(sq(p4), mono(2, 4, 9)), R, 2, 8)[0].sqrt()
    iW, iZ = ip(a, b), ip(h3, h4); Win = (B(q(dn(al, be)))+rW).sqrt()+iW; Zin = (B(q(dn(A3, A4)))+rZ).sqrt()+iZ
    S('inside * R^3: W: d %.3e rho %.3e Ig %.3e | Z: d %.3e rho %.3e Ih %.3e (tails %.1e %.1e)', dn(al, be)**.5, rW.sqrt(), iW, dn(A3, A4)**.5, rZ.sqrt(), iZ, t1, t2)
    # outside norms
    uh = add(mul(U, 1+KAP), CON(-2)); hs = [a, b, mul(a, uh), mul(b, uh)]; P = [('rho', ONE), ('rho', w2)]+[('I', mul(sq(hs[k]), mono(2, 2, 4)) if k % 2 == 0 else mul(sym(mul(sq(hs[k]), mono(2, 4, 9))), 1)) for k in range(4)]; O, nb = outside(R, P); O = [B(v) for v in O]
    od = lambda p3, p4: (part(mul(sq(p3), mono(2, 2, Fr(2, 3))), R, 'out')/R6+2*part(mul(sq(p4), q4), R, 'out')/Rb**8).sqrt()
    oI = lambda i, j: O[i].sqrt()/Rb**3+2*O[j].sqrt()/Rb**4; R3 = Rb**3
    Wo = R3*(O[0].sqrt()+od(al, be)+oI(2, 3)); Zo = R3*(O[1].sqrt()+od(A3, A4)+oI(4, 5)); W = (Win**2+Wo**2).sqrt(); Z = (Zin**2+Zo**2).sqrt()
    S('outside * R^3: rho %.3e (3-u)rho %.3e total W %.3e Z %.3e ; W %.4e Z %.4e boxes %.0f', R3*O[0].sqrt(), R3*O[1].sqrt(), Wo, Zo, W, Z, nb)
    rs = (2*W*W+4*W*Wo).sqrt(); zs = (2*Z*Z+4*Z*Zo).sqrt()                           # R^3 * norms of r_*, zeta_*
    # derivative of <g rho4> (only outside) and of <g^2 I>, J >= 0 part dropped (R J' > 0)
    k3, k4 = add(mul(a, add(CON(4), mul(U, -2))), theta(a)), add(mul(b, add(CON(4), mul(U, -2))), theta(b)); T1 = 2*(R3*O[0].sqrt())*(R3*od(k3, k4))
    m3, m4 = add(mul(a, add(CON(3), mul(U, -2))), mul(theta(a), 2)), add(mul(b, add(CON(3), mul(U, -2))), mul(theta(b), 2)); Ig = (iW**2+(R3*oI(2, 3))**2).sqrt(); T2 = Ig*B(q(dn(m3, m4))).sqrt()
    # exchange
    P3 = lambda f, g3: add(mul(mul(ab(f), mono(1, 1, 2)), 1/R**3), mul(add(mul(ab(g3), mono(1, 2, 3)), sw(mul(ab(g3), mono(1, 2, 3)))), 1/R**4))
    gh, Eg = P3(a, b), P3(add(theta(a), mul(a, -1)), add(theta(b), mul(b, -1))); Lg, ELg = P3(la, lb), P3(add(theta(la), mul(la, -1)), add(theta(lb), mul(lb, -1))); g1 = add(ONE, gh); f = four
    uu = {(1, 0, 0, 0): Fr(1), (0, 1, 0, 0): Fr(1), (0, 0, 1, 0): Fr(1), (0, 0, 0, 1): Fr(1), (0, 0, 0, 0): Fr(-5)}; up = dict(uu); up[0, 0, 0, 0] = Fr(-6)
    pI = add4(mul4(f(g1, 0), f(g1, 1), uu), mul4(f(g1, 0), f(Eg, 1)), mul4(f(g1, 1), f(Eg, 0))); p0 = add4(mul4(f(g1, 1), f(Lg, 0), up), mul4(f(Lg, 0), f(Eg, 1)), mul4(f(g1, 1), f(ELg, 0)))
    XI = exch(pI, R, True); top = exch.top; X0 = exch(p0, R, False); T3 = R6*(XI+X0); assert 6+top+6 <= 2*R, 'monotone'
    u3 = {(0, 1, 0, 0): Fr(1), (0, 0, 1, 0): Fr(1), (0, 0, 0, 0): Fr(3)}; NS = exch(add4(mul4(f(g1, 0), f(g1, 1), u3), mul4(f(g1, 0), f(Eg, 1))), R, False)*2; SX = exch(mul4(f(g1, 0), f(g1, 1)), R, False)
    # energy: x = -1-E
    XX = exch(add4(mul4(f(g1, 0), f(g1, 1))), R, True)+exch(mul4(f(g1, 1), f(Lg, 0)), R, False); J = (-2*Rb).exp()*(Rb**2/6+Rb)
    g2 = Fr(2, 3)*full(mul(sq(a), q3))/R**6+2*full(mul(sq(b), q4))/R**8; dg2 = 6*Fr(2, 3)*full(mul(sq(a), q3))/R**6+16*full(mul(sq(b), q4))/R**8
    gam = arb(22)/100-1/Rb-arb(3)/2/Rb**2; mQ = B(q(c6))/R6+B(q(c8))/Rb**8+J+2*O[0].sqrt()*od(a, b)+Ig*(B(q(dn(a, b)))).sqrt()/R6+XX; nh = 1-SX; assert B(q(c6))/R6 > 2*O[0].sqrt()*od(a, b)+Ig*(B(q(dn(a, b)))).sqrt()/R6+XX+J, 'E < -1'   # -Q/2, N/2 >= nh
    A0 = mQ/nh; w = rs/R3/(2*nh).sqrt(); bq = 1-2*w/gam; disc = bq*bq-4*(A0+w*w/gam)/gam; x = 2*(A0+w*w/gam)/(bq+disc.sqrt()); xbig = gam*(bq+disc.sqrt())/2; x0 = 1/Rb+3/Rb**2; assert xbig > x0, 'second branch'
    rE = rs+R3*x*(2*(1+B(q(g2))+SX)).sqrt(); un2 = 2*((arb(3)/2).sqrt()+(B(q(Fr(2, 3)*full(mul(sq(h3), q3))))/R6+2*B(q(full(mul(sq(h4), q4))))/Rb**8).sqrt()); zE = zs+R3*x*un2
    best = None
    for i in range(5, 60):
        mu = arb(i)/100; c = mu/(1-mu)/gam+(1/mu-1+x+x/(mu*(1-mu)))/gam**2; best = c if best is None or c < best else best
    T4 = rE*zE/gam; T5 = best*rE*rE/2; T6 = R6*x*(B(q(dg2))+NS); main6 = 6*B(q(c6)); tot = T1+T2+T3+T4+T5+T6
    S('gap %.5f x %.3e | times R^6: main 6 c6 = %.4f (and 8 c8/R^2 = %.4f)', gam, x, main6, 8*B(q(c8))/Rb**2)
    S('subtractions: g rho %.3f, g^2 I %.3f, exchange %.3f, 2 res res\'/gap %.3f, res^2 %.3f, norm %.1e ; total %.4f', T1, T2, T3, T4, T5, T6, tot); ok = float(tot.upper())
    print('total at R = %s: %.4f ; c6 %.7f c8 %.5f mem %.0f MB' % (R, ok, float(c6), float(c8), resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6), flush=True); return ok, c6, c8
if __name__ == '__main__':
    KAP = Fr(sys.argv[2]); L = [Fr(v) for v in sys.argv[3:]]; V = [run(R, sys.argv[1] if R == L[0] else None) for R in L]; good = True
    for i, R in enumerate(L):                                                     # on [L_i, L_{i+1}]: subtractions <= total(L_i), main >= 6 c6 + 8 c8/L_{i+1}^2 ; on [L_last, inf): main >= 6 c6
        tot, c6, c8 = V[i]; m = 6*c6+(8*c8/L[i+1]**2 if i+1 < len(L) else 0); ok = float(m)*(1-1e-12) > tot; good &= ok
        print('  [%s, %s): main >= %.4f, subtractions <= %.4f %s' % (R, L[i+1] if i+1 < len(L) else 'infinity', float(m), tot, 'OK' if ok else 'FAIL'))
    print("RESULT large A: E'(R) > 0 for all R >= %s : %s" % (L[0], 'OK' if good else 'FAIL'))
