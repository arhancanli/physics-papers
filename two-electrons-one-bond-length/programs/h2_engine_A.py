# H2, program A: certified integrals for one James-Coolidge function psi = e^{-al(xi1+xi2)} sum_u rho^u P_u, rho = 2 r12/R, k = R/2.
# chi = k^2 (H - z) psi = chi0 - k^2 z psi. Returns balls for  S = int psi^2, T = int psi chi0, B0 = int rho chi0^2, B1 = int rho chi0 psi, B2 = int rho psi^2 (same constant dropped).
# Upper bound: E <= T/(k^2 S). Lower bound (one level of h1+h2 below z in the sector): E >= z if int rho chi^2 < k int psi chi.
import sys, time, resource
from flint import arb, acb, fmpq, fmpq_poly, arb_poly, acb_poly, fmpq_mpoly_ctx, Ordering, ctx
ctx.prec = 200
C4 = fmpq_mpoly_ctx.get(('x', 'e', 'y', 'f'), Ordering.lex)                     # x = xi1, e = eta1, y = xi2, f = eta2
x, e, y, f = C4.gens(); one = C4.from_dict({(0, 0, 0, 0): fmpq(1)}); zero = one-one
def mem(limit=95e6):
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if m > limit: print('RESULT stopped by own memory limit', m, 'FAIL'); sys.exit(3)
    return m/1e6
def swap(p): return C4.from_dict({(c, d, a, b): v for (a, b, c, d), v in p.to_dict().items()}) if p != 0 else p
def D(p, i): return p.derivative(i) if p != 0 else p
W = (x**2+e**2+y**2+f**2-2)*fmpq(1, 2)-x*e*y*f
M2 = (x**2-1)*(1-e**2)*(y**2-1)*(1-f**2)
D1, D2 = x**2-e**2, y**2-f**2
def avg_table(smax):
    """average over phi of rho^s = even: poly ; odd: poly*K0 + poly*(m K1); returns dict s -> {'1':p} or {'0':p,'1m':q}"""
    A = 2*W; Q = A*A-4*M2; t = {0: {'e': one}, 2: {'e': A}}
    t[-1] = {'0': one, 'm': zero}; t[1] = {'0': A, 'm': one*(-2)}                  # rho = rho^2/rho, rho^2 = A - 2 m cos
    for s in range(4, smax+1, 2):                                                   # sigma = s/2 - 1: (sigma+1)J_{sigma+1} = (2 sigma+1) A J_sigma - sigma Q J_{sigma-1}
        g = fmpq(s, 2)-1; t[s] = {'e': (A*t[s-2]['e']*(2*g+1)-Q*t[s-4]['e']*g)*(1/(g+1))}
    for s in range(3, smax+1, 2):
        g = fmpq(s, 2)-1; t[s] = {h: (A*t[s-2][h]*(2*g+1)-Q*t[s-4][h]*g)*(1/(g+1)) for h in ('0', 'm')}
    return t
def chi_parts(P, al, k):
    """chi0 = sum_w rho^w (N1_w/D1 + N2_w/D2 + N3_w); P = list of polynomials P_u"""
    N1, N3 = {}, {}
    def ad(d, w, p):
        if p != 0: d[w] = d.get(w, zero)+p
    for u, p in enumerate(P):
        if p == 0: continue
        fx = D(p, 0)-p*al; fe = D(p, 1); fxx = D(fx, 0)-fx*al; fee = D(fe, 1)
        L = (x**2-1)*fxx+2*x*fx+(1-e**2)*fee-2*e*fe
        ad(N1, u, L*fmpq(-1, 2)-x*p*(2*k)-(x*fx-e*fe)*fmpq(u, 2))
        if u: ad(N1, u-2, (((x**2-1)*(x-e*y*f)-x*W)*fx+((1-e**2)*(e-x*y*f)+e*W)*fe)*(-u))
        if u: ad(N3, u-2, p*(-u*(u+1)))
        ad(N3, u-1, p*k); ad(N3, u, p*(k/2))
    return N1, N3
LEG = [fmpq_poly([1]), fmpq_poly([0, 1])]
WL = [fmpq_poly([0]), fmpq_poly([1])]                                             # Q_l = P_l Lam/2 - WL_l, Lam = ln((x+1)/(x-1))
X1 = fmpq_poly([0, 1])
def leg(l):
    while len(LEG) <= l:
        n = len(LEG); LEG.append((X1*LEG[n-1]*(2*n-1)-LEG[n-2]*(n-1))*fmpq(1, n)); WL.append((X1*WL[n-1]*(2*n-1)-WL[n-2]*(n-1))*fmpq(1, n))
    return LEG[l]
def etaint(p): return sum((p[2*i]*fmpq(2, 2*i+1) for i in range(p.degree()//2+1)), fmpq(0))
def assemble(G):
    """G[(kernel, delta)] polynomial (all symmetric factors included). Returns list of (kernel, l, b, C0, C1): integrand e^{-2 al x} (C0 + C1 Lam/x) S_{kernel,l,b}(x)"""
    out = {}
    omt = fmpq_poly([1, 0, -1])
    for (kn, dl), p in G.items():
        if p == 0: continue
        byb = {}
        for (a, c, b, d), v in p.to_dict().items(): byb.setdefault(b, {}).setdefault(d, []).append((a, c, v))
        for b, dd in byb.items():
            dmax = max(dd)
            for l in ([0] if kn == 'e' else range(0 if kn == '0' else 1, dmax+(1 if kn == '0' else 2))):
                fac = fmpq_poly([1]) if kn == 'e' else leg(l) if kn == '0' else omt*leg(l).derivative()
                Q = {}                                                            # polynomial in (x, eta1)
                for d, lst in dd.items():
                    w = etaint(fac*X1**d)
                    if w == 0: continue
                    for a, c, v in lst: Q[(a, c)] = Q.get((a, c), fmpq(0))+v*w
                if not Q: continue
                byc = {}
                for (a, c), v in Q.items(): byc.setdefault(c, {})[a] = v
                C0 = fmpq_poly([0]); C1 = fmpq_poly([0])
                for c, da in byc.items():
                    pa = fmpq_poly([da.get(i, fmpq(0)) for i in range(max(da)+1)]); g = fac*X1**c
                    if dl == 0: C0 += pa*etaint(g)
                    else:                                                          # int eta^{2j}/(x^2-eta^2) = x^{2j-1} Lam - sum_{i<j} 2 x^{2(j-1-i)}/(2i+1)
                        for j in range(g.degree()//2+1):
                            gj = g[2*j]
                            if gj == 0: continue
                            C1 += pa*X1**(2*j)*gj
                            for i in range(j): C0 -= pa*X1**(2*(j-1-i))*(gj*fmpq(2, 2*i+1))
                key = (kn, l, b); o = out.get(key, (fmpq_poly([0]), fmpq_poly([0]))); out[key] = (o[0]+C0, o[1]+C1)
    return out
def hat(p, c):                                                                    # int_x^inf p e^{-ct} = e^{-cx} hat(x)
    r = fmpq_poly([0]); q = p; m = 1/c
    while q != 0: r += q*m; q = q.derivative(); m = m/c
    return r
def integrate(outs, al):
    """outs: list of assembled dictionaries; returns arb values of int_1^inf"""
    c = 2*al; ex = arb(c); t2 = fmpq_poly([-1, 0, 1]); keys = sorted(set().union(*[set(o) for o in outs])); prep = []; lmax = max(k[1] for k in keys)
    em, ep = (-ex).exp(), ex.exp()
    for (kn, l, b) in keys:
        if kn == 'e': prep.append((kn, l, arb((hat(X1**b, c))(fmpq(1)))*em)); continue
        if kn == '0': pin = X1**b*leg(l); lam = pin*fmpq(1, 2); rest = X1**b*WL[l]*(-1); cf = fmpq(2*l+1)
        else: pin = X1**b*t2*leg(l).derivative(); lam = pin*fmpq(1, 2); rest = X1**b*(leg(l)+t2*WL[l].derivative())*(-1); cf = fmpq(-(2*l+1), l*l*(l+1)**2)
        hp = hat(pin, c); hl = hat(lam, c); q1, r1 = divmod(hl, t2); hq = hat(q1, c)
        # inner 1..x of pin: e^{-c} hp(1) - e^{-cx} hp(x);  x..inf of lam*Lam + rest
        prep.append((kn, l, arb(hp(fmpq(1)))*em, arb_poly(hp), arb_poly(hl), arb_poly(hat(rest, c)-hq*2), arb(hl(fmpq(1)))*em, arb(hl(fmpq(-1)))*ep, arb(cf)))
    CP = [[(arb_poly(o[k][0]), arb_poly(o[k][1])) if k in o else None for k in keys] for o in outs]
    LP = [arb_poly(leg(l)) for l in range(lmax+1)]; WP = [arb_poly(WL[l]) for l in range(lmax+1)]; LD = [arb_poly(leg(l).derivative()) for l in range(lmax+1)]; WD = [arb_poly(WL[l].derivative()) for l in range(lmax+1)]
    nan = acb(arb('nan'))
    cache = {}
    def point(s):
        E = s.exp(); X = 1+E; Lam = (2+E).log()-s; dec = (-ex*X).exp(); e1 = (ex*E).expint(1); e2 = (ex*(X+1)).expint(1); t = X*X-1
        P = [p(X) for p in LP]; Q = [P[l]*Lam/2-WP[l](X) for l in range(lmax+1)]; PD = [p(X) for p in LD]; QD = [t*PD[l]*Lam/2-P[l]-t*WD[l](X) for l in range(lmax+1)]   # QD = (x^2-1) Q_l'
        SS = []
        for pr in prep:
            if pr[0] == 'e': SS.append(acb(pr[2])); continue
            kn, l, h1, hp, hl, hr, g1, g2, cf = pr
            inner = h1-dec*hp(X); outer = dec*(hl(X)*Lam+hr(X))-g1*e1+g2*e2
            if kn == '0': SS.append(cf*(Q[l]*inner+P[l]*outer))
            else: SS.append(cf*(QD[l]*inner+t*PD[l]*outer))
        return X, Lam/X, dec*E, SS
    def mk(i):
        def fn(s, d):
            if not (abs(s.imag) < 3): return nan
            key = (s.real.mid().man_exp(), s.real.rad().man_exp(), s.imag.mid().man_exp(), s.imag.rad().man_exp())
            if key not in cache:
                X, lx, w, SS = point(s); cache[key] = tuple(sum(((cp[0](X)+cp[1](X)*lx)*Sv for cp, Sv in zip(C, SS) if cp), acb(0))*w for C in CP)
            return cache[key][i]
        return fn
    # the two ends. No cancellation is used: absolute values of all coefficients and terms.
    ab = lambda p: arb_poly([abs(arb(p[i])) for i in range(p.degree()+1)]) if p.degree() >= 0 else arb_poly([0])
    def crude(s):
        """sum of absolute values of all terms of the integrand (without the factor dec*E) at real s, |Q_l| <= Q_0 for l >= 0, |(x^2-1)Q_l'| <= 2 l x Q_0"""
        E = arb(s).exp(); X = 1+E; Lam = (2+E).log()-s; Q0 = Lam/2; e1 = acb(ex*E).expint(1).real; e2 = acb(ex*(X+1)).expint(1).real; t = X*X-1; dec = (-ex*X).exp(); SS = []
        for pr in prep:
            if pr[0] == 'e': SS.append(abs(pr[2])); continue
            kn, l, h1, hp, hl, hr, g1, g2, cf = pr; inner = abs(h1)+dec*ab(hp)(X); outer = dec*(ab(hl)(X)*Lam+ab(hr)(X))+abs(g1)*e1+abs(g2)*e2
            SS.append(abs(cf)*(Q0*inner+ab(LP[l])(X)*outer) if kn == '0' else abs(cf)*(2*l*X*Q0*inner+t*ab(LD[l])(X)*outer))
        return X, dec*E, [sum(((ab(cp[0])(X)+ab(cp[1])(X)*Lam)*Sv for cp, Sv in zip(C, SS) if cp), arb(0)) for C in CP]
    # below: for s <= -60 every factor Lam, Q_0, E1 grows at most like |s|/60, two such factors at most (E1: up to 60/(60-a), a = gamma + ln c < 3): int e^{s+60}(s/60)^2 ds < 1.04; all together < 1.2
    X, w, lo = crude(-60); low = [v*w*arb('1.2') for v in lo]
    # above: X >= 149, terms are bounded by (power of X of degree <= 60) e^{-cX}, times functions that decrease: e^{-cX/2} takes care of the power if 60/X < c/2
    X, w, hi = crude(5); assert X*ex/2 > 60 and max(max(o[k][0].degree(), o[k][1].degree())+2*k[1]+k[2]+4 for o in outs for k in o) <= 60
    high = [v*w*2/ex for v in hi]
    integrate.ends = [max(float(a.upper()), float(b.upper())) for a, b in zip(low, high)]
    res = []
    for i in range(len(outs)):
        v = arb(0); cuts = [-60, -20, -8, -3, -1, 0, 1, 2, 3, 4, 5]
        for a, b in zip(cuts, cuts[1:]): v += acb.integral(mk(i), acb(a), acb(b), rel_tol=arb(2)**-60, abs_tol=arb(2)**-60).real
        r = (low[i]+high[i]).upper(); res.append(v+(-arb(r)).union(arb(r))); mem()
    integrate.points = len(cache)
    return res
def quantities(P, al, k):
    U = len(P)-1; AV = avg_table(2*U+2); N1, N3 = chi_parts(P, al, k); PP = {u: p for u, p in enumerate(P) if p != 0}
    def new(): return {}
    def put(G, s, dl, p):
        for h, a in AV[s].items():
            if a != 0: G[(h, dl)] = G.get((h, dl), zero)+p*a
    S, T, B0, B1, B2 = [{} for _ in range(5)]
    for u, p in PP.items():
        for v, q in PP.items(): put(S, u+v, 0, p*q*D1*D2); put(B2, u+v+1, 0, p*q*D1*D2)
        for G, sh in ((T, 0), (B1, 1)):
            for w, n in N1.items(): put(G, u+w+sh, 0, p*n*D2*2)
            for w, n in N3.items(): put(G, u+w+sh, 0, p*n*D1*D2)
    N2 = {w: swap(n) for w, n in N1.items()}
    for w, n in N1.items():
        for v, m in N1.items(): put(B0, w+v+1, 1, n*m*D2*2)
        for v, m in N2.items(): put(B0, w+v+1, 0, n*m*2)
        for v, m in N3.items(): put(B0, w+v+1, 0, n*m*D2*4)
    for w, n in N3.items():
        for v, m in N3.items(): put(B0, w+v+1, 0, n*m*D1*D2)
    return integrate([assemble(G) for G in (S, T, B0, B1, B2)], al)
def bounds(P, al, R):
    """upper bound of E and best z with int rho chi^2 < k int psi chi"""
    k = R/2; S, T, B0, B1, B2 = quantities(P, al, k); K = arb(k); K2 = K*K
    up = T/(K2*S)
    ok = lambda z: (B0-2*K2*z*B1+K2*K2*z*z*B2) < K*(T-K2*z*S)
    lo, hi = float(up.mid())-1.0, float(up.mid())+1e-3
    if not ok(arb(lo)):                                                           # scan for an admissible z
        c = [lo+i*.01 for i in range(100)]; c = [z for z in c if ok(arb(z))]
        if not c: return up, None, (S, T, B0, B1, B2)
        lo = c[-1]
    for _ in range(40):
        z = (lo+hi)/2
        if ok(arb(z)): lo = z
        else: hi = z
    return up, lo, (S, T, B0, B1, B2)
def load(name):
    import json
    from fractions import Fraction
    d = json.load(open(name)); fr = lambda v: (lambda F: fmpq(F.numerator, F.denominator))(Fraction(str(v)))
    P = {}
    for (a, b, c, g, u), v in zip(d['terms'], d['c']):
        q = x**a*e**b*y**c*f**g
        if (a, b) != (c, g): q = q+x**c*e**g*y**a*f**b
        P[u] = P.get(u, zero)+q*fr(repr(v))
    return [P.get(u, zero) for u in range(max(P)+1)], fr(d['al']), fr(d['R']), d
if __name__ == '__main__':
    for name in sys.argv[1:]:
        t0 = time.time(); P, al, R, d = load(name); up, lo, q = bounds(P, al, R)
        k = d['R']/2; r = [float((q[i]/q[0]).mid()) for i in range(5)]; m = [v/d['est'][0] for v in d['est']]     # compare: T/S = k^2 <H>, B0/S = int rho chi0^2 = k^3 <H r12 H>, ...
        print('compare with sampling: <H> %.5f %.5f | <H r H> %.4f %.4f | <H r> %.4f %.4f | <r> %.4f %.4f' % (r[1]/k**2, m[1], r[2]/k**3, m[2], r[3]/k, m[3], r[4]*k, m[4]))
        print('ends', ['%.1e' % v for v in integrate.ends]); print('RESULT H2 R %s al %s K %d : E <= %s , E >= %s (one level) time %.0fs mem %.0f' % (R, al, len(d['c']), up.str(12), lo, time.time()-t0, mem()), flush=True)
