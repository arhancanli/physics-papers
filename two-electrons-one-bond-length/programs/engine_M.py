# Middle region, program A: certified bilinear integrals for a family phi(tau) = sum_i tau^i phi_i (data/fam). Built on h2_engine_A.py (tables, Legendre functions, reduction).
# k^2 H f = That f + k Vhat f. Operators: 'K' = That, 'V' = Vhat, 'P' = identity. Output: <A phi_i, B phi_j> with weight 1 ('1') and weight rho = 2 r12/R ('r'), common constant dropped.
import sys, os, json, time, math, resource
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import h2_engine_A as A
from flint import arb, acb, fmpq, fmpq_poly, arb_poly, ctx
PREC = 420
x, e, y, f, one, zero, D, swap = A.x, A.e, A.y, A.f, A.one, A.zero, A.D, A.swap
LIM = float(os.environ.get('MEMLIM', '95e6'))
def mem():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*(1 if sys.platform == 'darwin' else 1024)
    if m > LIM: print('RESULT stopped by own memory limit', m, 'FAIL', flush=True); sys.exit(3)
    return m/1e6
def rat(v): F = Fraction(repr(v)) if isinstance(v, float) else Fraction(v); return fmpq(F.numerator, F.denominator)
def load(name):
    """polynomials P[i][u]; a term, its image under exchange, under inversion and under both"""
    d = json.load(open(name)); p = [rat(v) for v in d['pJ']]; q = {}
    for nm, v in (('e', e), ('f', f)):
        for s in (1, -1): q[nm, s] = sum((v**i*(c*s**i) for i, c in enumerate(p)), zero)
    out = []
    for row in d['C']:
        acc = {}                                                                 # (u, s1, s2) -> polynomial, multiplied by pJ(s1 e) pJ(s2 f) at the end
        for (typ, a, b, c, dd, u), v in zip(d['terms'], row):
            t2 = -1 if typ == 0 else 1; sg = (-1)**(b+dd); v = rat(v)
            for (pa, qa, s, f0) in (((a, b), (c, dd), 1, 1), ((c, dd), (a, b), t2, 1), ((a, b), (c, dd), -1, sg), ((c, dd), (a, b), -t2, sg)):
                key = (u, s, s*t2); acc[key] = acc.get(key, zero)+x**pa[0]*e**pa[1]*y**qa[0]*f**qa[1]*(v*f0)
        P = {}
        for (u, s1, s2), g in acc.items():
            if g != 0: P[u] = P.get(u, zero)+g*q['e', s1]*q['f', s2]
        out.append([P.get(u, zero) for u in range(max(P)+1)])
    return out, rat(d['al']), rat(d['Rc']), d
def op(name, P, al):
    """That f, Vhat f or f as sum_w rho^w (N1_w/D1 + sym + N3_w)"""
    N1, N3 = {}, {}
    def ad(d, w, p):
        if p != 0: d[w] = d.get(w, zero)+p
    for u, p in enumerate(P):
        if p == 0: continue
        if name == 'P': ad(N3, u, p)
        elif name == 'V': ad(N1, u, x*p*(-2)); ad(N3, u-1, p); ad(N3, u, p*fmpq(1, 2))
        else:
            fx = D(p, 0)-p*al; fe = D(p, 1); fxx = D(fx, 0)-fx*al; fee = D(fe, 1); L = (x**2-1)*fxx+2*x*fx+(1-e**2)*fee-2*e*fe
            ad(N1, u, L*fmpq(-1, 2)-(x*fx-e*fe)*fmpq(u, 2))
            if u: ad(N1, u-2, (((x**2-1)*(x-e*y*f)-x*A.W)*fx+((1-e**2)*(e-x*y*f)+e*A.W)*fe)*(-u)); ad(N3, u-2, p*(-u*(u+1)))
    return N1, N3
def bilinear(X, Y, sh, AV):
    N1, N3 = X; M1, M3 = Y; G = {}
    def put(s, dl, p):
        for h, a in AV[s].items():
            if a != 0: G[(h, dl)] = G.get((h, dl), zero)+p*a
    pre = {}
    def col(s, dl, p): pre[(s, dl)] = pre.get((s, dl), zero)+p
    for w, n in N1.items():
        for v, m in M1.items(): col(w+v+sh, 1, n*m*A.D2*2); col(w+v+sh, 0, n*swap(m)*2)
        for v, m in M3.items(): col(w+v+sh, 0, n*m*A.D2*2)
    for w, n in N3.items():
        for v, m in M1.items(): col(w+v+sh, 0, n*m*A.D2*2)
        for v, m in M3.items(): col(w+v+sh, 0, n*m*A.D1*A.D2)
    for (s, dl), p in pre.items():
        if p != 0: put(s, dl, p)
    return A.assemble(G)
S0, S1 = -60, 5.0                                                               # range of s = ln(xi1 - 1)
PANELS = list(zip(*(lambda c: (c, c[1:]))([-60, -48, -38, -30, -23, -17, -12, -8, -5, -3, -1.5, -.5, .25, .75, 1.25, 1.75, 2.25, 2.75, 3.25, 3.75, 4.25, 5]))); TOL = 1e-19; NMAX = 160
VERB = False
def integrate(outs, al):
    """int_1^inf dxi1 of e^{-2 al x}(C0 + C1 Lam/x) S(x): S by the closed formulas of h2_engine_A. Gauss-Legendre panels in s with real nodes; the error bound uses the majorant of the integrand
    (absolute values of all coefficients and terms) on a Bernstein ellipse: |I - Q_n| <= (64/15) M rho^{-2(n-1)}/(1-rho^-2) * half length"""
    ctx.prec = PREC; hat, leg, WL, X1 = A.hat, A.leg, A.WL, A.X1; c = 2*al; ex = arb(c); t2 = fmpq_poly([-1, 0, 1]); keys = sorted(set().union(*[set(o) for o in outs])); prep = []; lmax = max(k[1] for k in keys); leg(lmax)
    em, ep = (-ex).exp(), ex.exp()
    for (kn, l, b) in keys:
        if kn == 'e': prep.append((kn, l, arb((hat(X1**b, c))(fmpq(1)))*em)); continue
        if kn == '0': pin = X1**b*leg(l); lam = pin*fmpq(1, 2); rest = X1**b*WL[l]*(-1); cf = fmpq(2*l+1)
        else: pin = X1**b*t2*leg(l).derivative(); lam = pin*fmpq(1, 2); rest = X1**b*(leg(l)+t2*WL[l].derivative())*(-1); cf = fmpq(-(2*l+1), l*l*(l+1)**2)
        hp = hat(pin, c); hl = hat(lam, c); q1, r1 = divmod(hl, t2); hq = hat(q1, c)
        prep.append((kn, l, arb(hp(fmpq(1)))*em, arb_poly(hp), arb_poly(hl), arb_poly(hat(rest, c)-hq*2), arb(hl(fmpq(1)))*em, arb(hl(fmpq(-1)))*ep, arb(cf)))
    CP = [[(j, arb_poly(o[k][0]), arb_poly(o[k][1])) for j, k in enumerate(keys) if k in o] for o in outs]; mem()
    rng = range(lmax+1); LP = [arb_poly(leg(l)) for l in rng]; WP = [arb_poly(WL[l]) for l in rng]; LD = [arb_poly(leg(l).derivative()) for l in rng]; WD = [arb_poly(WL[l].derivative()) for l in rng]
    def point(s):
        E = s.exp(); X = 1+E; Lam = (2+E).log()-s; dec = (-ex*X).exp(); e1 = acb(ex*E).expint(1).real; e2 = acb(ex*(X+1)).expint(1).real; t = X*X-1
        P = [p(X) for p in LP]; Q = [P[l]*Lam/2-WP[l](X) for l in rng]; PD = [p(X) for p in LD]; QD = [t*PD[l]*Lam/2-P[l]-t*WD[l](X) for l in rng]; SS = []
        for pr in prep:
            if pr[0] == 'e': SS.append(pr[2]); continue
            kn, l, h1, hp, hl, hr, g1, g2, cf = pr; inner = h1-dec*hp(X); outer = dec*(hl(X)*Lam+hr(X))-g1*e1+g2*e2
            SS.append(cf*(Q[l]*inner+P[l]*outer) if kn == '0' else cf*(QD[l]*inner+t*PD[l]*outer))
        lx = Lam/X; w = dec*E; return [sum(((c0(X)+c1(X)*lx)*SS[j] for j, c0, c1 in C), arb(0))*w for C in CP]
    # majorants: absolute values of the coefficients of p(1 + E) as a polynomial in E (Legendre functions have positive coefficients there: no loss)
    sh = arb_poly([1, 1])
    def ab(p):
        if p.degree() < 0: return arb_poly([0])
        ctx.prec = PREC; p = p(sh); ctx.prec = 64; return arb_poly([arb(abs(p[i]).upper()) for i in range(p.degree()+1)])
    PR = [pr if pr[0] == 'e' else (pr[0], pr[1], abs(pr[2]), ab(pr[3]), ab(pr[4]), ab(pr[5]), abs(pr[6]), abs(pr[7]), abs(pr[8])) for pr in prep]; CA = [[(j, ab(c0), ab(c1)) for j, c0, c1 in C] for C in CP]; aL, aW, aD, aV = [[ab(p) for p in q] for q in (LP, WP, LD, WD)]; ctx.prec = PREC; mem()
    def major(x0, x1, y0):
        """|integrand| for Re s in [x0, x1], |Im s| <= y0 < pi/2: X = 1 + E, |E| <= Y, Re X >= 1 + e^{x0} cos y0, |ln(1+2/E)| <= ln(1+2 e^{-x0}) + pi, |E1(z)| <= E1(Re z)"""
        ctx.prec = 64; ce = arb(x0).exp()*arb(y0).cos(); Y = Eu = arb(x1).exp(); Lam = (1+2*(-arb(x0)).exp()).log()+arb.pi(); dec = (-ex*(1+ce)).exp(); e1 = acb(ex*ce).expint(1).real; e2 = acb(ex*(2+ce)).expint(1).real; t = Y*(Y+2)
        P = [p(Y) for p in aL]; Q = [P[l]*Lam/2+aW[l](Y) for l in rng]; PD = [p(Y) for p in aD]; QD = [t*PD[l]*Lam/2+P[l]+t*aV[l](Y) for l in rng]; SS = []
        for pr in PR:
            if pr[0] == 'e': SS.append(abs(pr[2])); continue
            kn, l, h1, hp, hl, hr, g1, g2, cf = pr; inner = h1+dec*hp(Y); outer = dec*(hl(Y)*Lam+hr(Y))+g1*e1+g2*e2; SS.append(cf*(Q[l]*inner+P[l]*outer) if kn == '0' else cf*(QD[l]*inner+t*PD[l]*outer))
        r = [(sum(((c0(Y)+c1(Y)*Lam/(1+ce))*SS[j] for j, c0, c1 in C), arb(0))*dec*Eu).upper() for C in CA]; ctx.prec = PREC; return [arb(v) for v in r]
    # below S0: X in [1, 1+e^S0]; all polynomials at this ball (no loss), every logarithm bounded by |s|+3 = 63 (|s|/60): at most three logarithms (Lam/x, Q_l, outer): int_{-inf}^{-60} e^s (|s|/60)^3 ds <= 1.06 e^-60
    Eb = arb(0).union(arb(S0).exp()); X = 1+Eb; lg = arb(64); e2 = acb(ex*(X+1)).expint(1).real; t = X*X-1; dec = (-ex*X).exp(); SS = []
    for pr in prep:
        if pr[0] == 'e': SS.append(abs(pr[2])); continue
        kn, l, h1, hp, hl, hr, g1, g2, cf = pr; inner = abs(h1-dec*hp(X)); outer = dec*(abs(hl(X))*lg+abs(hr(X)))+abs(g1)*lg+abs(g2*e2); P = abs(LP[l](X)); q0 = P*lg/2+abs(WP[l](X)); q1 = t*abs(LD[l](X))*lg/2+P+t*abs(WD[l](X))
        SS.append(abs(cf)*(q0*inner+P*outer) if kn == '0' else abs(cf)*(q1*inner+abs(t*LD[l](X))*outer))
    low = [(sum(((abs(c0(X))+abs(c1(X))*lg)*SS[j] for j, c0, c1 in C), arb(0))*dec*arb(S0).exp()*arb('1.1')).upper() for C in CP]
    dg = max(max(o[k][0].degree(), o[k][1].degree())+2*k[1]+k[2]+4 for o in outs for k in o); assert (1+arb(S1).exp())*ex/2 > dg, 'upper end'; high = [(v*2/ex).upper() for v in major(S1, S1, 0)]    # beyond S1 the majorant falls like e^{-cX/2}
    res = [arb(0)]*len(outs); err = [arb(0)]*len(outs); npt = 0
    for a, b in PANELS:
        half = arb(b-a)/2; mid = arb(a+b)/2; cand = []
        for br in ('0.5', '0.8', '1.1', '1.35'):                                  # semi-minor axis of the ellipse in s
            z = float(br)/float(half); rho = z+math.sqrt(z*z+1); ha = float(half)*(rho+1/rho)/2*(1+1e-12); cand.append((major(float(mid)-ha, float(mid)+ha, float(br)*(1+1e-12)), arb(rho*(1-1e-12))))
        for n in range(12, NMAX+1, 4):                                              # smallest n with bound <= TOL for all outputs
            best = None
            for M, q in cand: f = arb(64)/15*q**(-2*(n-1))/(1-q**-2)*half; e = [(v*f).upper() for v in M]; best = e if best is None else [min(u, v, key=float) for u, v in zip(best, e)]
            if max(map(float, best)) <= TOL: break
        err = [(u+v).upper() for u, v in zip(err, best)]
        if VERB: print('panel', a, b, n, 'error %.1e' % max(map(float, best)), flush=True)
        for k in range(n):
            x, w = arb.legendre_p_root(n, k, weight=True); v = point(mid+half*x); npt += 1; res = [r_+w*half*v_ for r_, v_ in zip(res, v)]
        mem()
    out = []
    for r_, e, l, h in zip(res, err, low, high): q = (e+l+h).upper(); out.append((r_+(-arb(q)).union(arb(q)), '%.0e %.0e %.0e' % (float(e), float(l), float(h))))
    integrate.points = npt; integrate.keys = len(keys); integrate.lmax = lmax; integrate.deg = dg
    return out
def jobs(nf):
    """list of (A, i, B, j, weight): with weight r all pairs, with weight 1 only against the identity"""
    L = []; O = ['K', 'V', 'P']
    for i in range(nf):
        for j in range(i, nf):
            for a in range(3):
                for b in range(3):
                    if i == j and b < a: continue
                    L.append((O[a], i, O[b], j, 'r'))
            for a in ('K', 'V', 'P'): L.append((a, i, 'P', j, '1'))
    return L
def main(name, part, parts, out):
    t0 = time.time(); ctx.prec = PREC; F, al, Rc, d = load(name); L = jobs(len(F))[part::parts]; AV = A.avg_table(2*max(len(P) for P in F)+1); ops = {}; outs = []
    for (a, i, b, j, w) in L:
        for q, n in ((a, i), (b, j)):
            if (q, n) not in ops: ops[(q, n)] = op(q, F[n], al)
        outs.append(bilinear(ops[(a, i)], ops[(b, j)], 1 if w == 'r' else 0, AV)); mem()
    ops.clear(); t1 = time.time(); res = integrate(outs, al)
    with open(out, 'w') as g:
        for (a, i, b, j, w), (v, r) in zip(L, res): g.write(json.dumps({'A': a, 'i': i, 'B': b, 'j': j, 'w': w, 'mid': v.mid().str(60, radius=False), 'rad': float(v.rad().upper())*1.0000001+1e-300, 'ends': r})+'\n')
    worst = max(float(v.rad().upper()) for v, r in res)
    print('RESULT matrix %s part %d/%d : %d integrals, largest radius %.1e, prepare %.0fs integrate %.0fs points %d keys %d lmax %d degree %d mem %.0f %s' % (os.path.basename(name), part, parts, len(L), worst, t1-t0, time.time()-t1, integrate.points, integrate.keys, integrate.lmax, integrate.deg, mem(), 'OK' if worst < 1e-12 else 'WIDE'), flush=True)
if __name__ == '__main__': main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4])
