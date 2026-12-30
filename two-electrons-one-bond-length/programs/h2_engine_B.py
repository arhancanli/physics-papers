# H2, program B: the same trial functions, separately derived and written. chi = [-Lap1/2 - Lap2/2 - k V + k/rho + k/2 - k^2 z] psi with t = m cos(phi) kept as a variable
# (rho^2 = a - 2t), Neumann expansion with all m <= 3, inner integrals by recursion, outer integral by Taylor panels in s = ln(xi1 - 1) with explicit remainder.
# Checks the two inequalities for given U and L: int psi chi_0 <= U k^2 int psi^2 (E <= U) and int rho chi^2 < k int psi chi at z = L.
import sys, json, time, math, resource
from fractions import Fraction
from flint import arb, fmpq, fmpq_poly, arb_series, fmpq_mpoly_ctx, Ordering, ctx
ctx.prec = 256; NT = 26; ctx.cap = NT+1
def mem(limit=95e6):
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if m > limit: print('RESULT B stopped by own memory limit', m, 'FAIL'); sys.exit(3)
    return m/1e6
RG = fmpq_mpoly_ctx.get(('x', 'e', 'y', 'f', 't'), Ordering.degrevlex); x, e, y, f, t = RG.gens(); ONE = RG.from_dict({(0,)*5: fmpq(1)}); NUL = ONE-ONE
a2 = x**2+e**2+y**2+f**2-2-2*x*y*e*f; MM = (x**2-1)*(1-e**2)*(y**2-1)*(1-f**2)
def ex(p): 
    return RG.from_dict({(c, d, a, b, n): v for (a, b, c, d, n), v in p.to_dict().items()}) if p != 0 else p
class Sum:                                                                     # sum over rho powers and denominators: key (w, d1, d2) with factor 1/(D1^d1 D2^d2)
    def __init__(s, d=None): s.d = d or {}
    def add(s, k, p):
        if p != 0: s.d[k] = s.d.get(k, NUL)+p
def apply_h(P, al, k, z):
    """chi of psi = e^{-al(x+y)} sum rho^u P_u for the variables (x,e) and by symmetry (y,f)"""
    out = Sum()
    for u, p in enumerate(P):
        if p == 0: continue
        one = {}
        px = p.derivative(0)-al*p; pe = p.derivative(1); lap = ((x**2-1)*px).derivative(0)-al*(x**2-1)*px+((1-e**2)*pe).derivative(1)
        one[u] = lap*fmpq(-1, 2)-2*k*x*p                                         # D1 * (-Lap f/2 - k V f)
        if u: # -(1/2) u rho^{u-2} grad q . grad f, q = rho^2
            one[u-2] = ((2*x*(x**2-1)-2*y*e*f*(x**2-1)-2*x*t)*px+(2*e*(1-e**2)-2*x*y*f*(1-e**2)+2*e*t)*pe)*fmpq(-u, 2)
        for w, q in one.items(): out.add((w, 1, 0), q); out.add((w, 0, 1), ex(q))
        if u: out.add((u-2, 0, 0), p*(-u*(u+1)))
        out.add((u-1, 0, 0), k*p); out.add((u, 0, 0), (k/2-k*k*z)*p)
    return out
def product(A, B, shift):
    """integrand A*B*rho^shift*D1*D2, key (power of rho, 1/D1 left?)"""
    D = (x**2-e**2, y**2-f**2); r = Sum()
    for (w, i, j), p in A.d.items():
        for (v, g, h), q in B.d.items():
            i2, j2 = i+g, j+h; m = p*q
            if j2 == 2 and i2 == 0: m = ex(m); i2, j2 = 2, 0                      # exchange symmetry: only 1/D1 occurs
            if i2 == 0: m = m*D[0]
            if j2 == 0: m = m*D[1]
            r.add((w+v+shift, 1 if i2 == 2 else 0, 0), m)
    return r
def cosmean(n):                                                                 # cos^n = sum_m tau_{n,m} cos(m phi)
    d = {}
    for i in range(n+1): m = abs(n-2*i); d[m] = d.get(m, fmpq(0))+fmpq(math.comb(n, i), 2**n)
    return d
def average(F):
    """returns {(m, dl): poly} with kernel N_m (without the factor [(x^2-1)(y^2-1)]^m moved into the kernel), and m = None for even powers"""
    out = {}
    def put(key, p):
        if p != 0: out[key] = out.get(key, NUL)+p
    for (s, dl, _), p in F.d.items():
        j = (s+1)//2 if s % 2 else s//2; assert j >= 0
        g = p*(a2-2*t)**j; byn = {}
        for (a, b, c, d, n), v in g.to_dict().items(): byn.setdefault(n, {})[(a, b, c, d, 0)] = v
        for n, dd in byn.items():
            q = RG.from_dict(dd)
            if s % 2 == 0:
                if n % 2 == 0: put((None, dl), q*MM**(n//2)*cosmean(n).get(0, fmpq(0)))
            else:
                for m, c in cosmean(n).items():                                    # m-th power: mm^n [..]^{m/2} = MM^{(n+m)/2}/MM^m * [(x2-1)(y2-1)(1-e2)(1-f2)]^m
                    put((m, dl), q*MM**((n-m)//2)*c)
    return out
PL = [fmpq_poly([1]), fmpq_poly([0, 1])]; WW = [fmpq_poly([0]), fmpq_poly([1])]; V = fmpq_poly([0, 1]); V2 = fmpq_poly([-1, 0, 1])
for n in range(1, 40): PL.append((PL[n]*V*(2*n+1)-PL[n-1]*n)*fmpq(1, n+1)); WW.append((WW[n]*V*(2*n+1)-WW[n-1]*n)*fmpq(1, n+1))
def pdm(l, m):
    p = PL[l]
    for _ in range(m): p = p.derivative()
    return p
def qtm(l, m):                                                                  # (x^2-1)^m Q_l^{(m)} = A Lam + B
    A, B = PL[l]*fmpq(1, 2), WW[l]*(-1)
    for i in range(m): A, B = V2*A.derivative()-V*A*(2*i), V2*B.derivative()-A*2-V*B*(2*i)
    return A, B
IT = 52                                                                      # terms of the expansions in 1/x^2 used for x >= 2.25
def absp(p): return fmpq_poly([abs(p[i]) for i in range(p.degree()+1)]) if p != 0 else p
def mom(p): return sum((p[i]*fmpq(2, i+1) for i in range(0, p.degree()+1, 2)), fmpq(0))
def reduce(avg):
    """eta integrals: {(m, l, b): (C0, C1)} polynomials in x; integrand e^{-c x} (C0 + C1 Lam/x) * kernel integral over y"""
    res = {}
    for (m, dl), p in avg.items():
        cols = {}
        for (a, b, c, d, _), v in p.to_dict().items(): cols.setdefault(c, []).append((a, b, d, v))
        dm = max(d for c in cols.values() for _, _, d, _ in c); mm = m or 0; w = fmpq_poly([1, 0, -1])**mm
        for l in ([0] if m is None else range(mm, dm+mm+1)):
            leg = (pdm(l, mm) if m is not None else fmpq_poly([1]))*w; my = [mom(leg*V**d) for d in range(dm+1)]
            for c, lst in cols.items():
                two = {}
                for a, b, d, v in lst:
                    if my[d] != 0: two.setdefault(b, {}); two[b][a] = two[b].get(a, fmpq(0))+v*my[d]
                C0, C1 = fmpq_poly([0]), fmpq_poly([0]); LQ, RM = fmpq_poly([0]), fmpq_poly([0])      # large x: C0 + C1 Lam/x = LQ/x^(2 IT) + remainder, |remainder| <= RM x^(-2 IT - 2) * 1.1
                for b, row in two.items():
                    pa = fmpq_poly([row.get(i, fmpq(0)) for i in range(max(row)+1)]); h = leg*V**b
                    if dl == 0: C0 += pa*mom(h); LQ += pa*mom(h)*V**(2*IT)
                    else:                                                          # I_i = int eta^i/(x^2-eta^2): I_0 = Lam/x, I_{i+2} = x^2 I_i - 2/(i+1)
                        c1, c0 = fmpq_poly([1]), fmpq_poly([0])
                        for i in range(0, h.degree()+1, 2): C1 += pa*c1*h[i]; C0 += pa*c0*h[i]; c1, c0 = c1*V*V, c0*V*V-fmpq(2, i+1)
                        for i in range(IT): LQ += pa*V**(2*IT-2-2*i)*mom(h*V**(2*i))
                        RM += absp(pa)*(2*sum((abs(h[i]) for i in range(h.degree()+1)), fmpq(0)))
                if C0 != 0 or C1 != 0:
                    key = (m, l, c); o = res.get(key, (fmpq_poly([0]),)*4); res[key] = (o[0]+C0, o[1]+C1, o[2]+LQ, o[3]+RM)
    return res
def E1(v):
    """decreasing function: values at the two ends of the ball (the library value for a wide ball is far too wide)"""
    return arb(v.lower()).expint(1).union(arb(v.upper()).expint(1))
def outer(res_list, c):
    cb = arb(c); NB = max(k[2]+2*(k[0] or 0)+k[1] for r in res_list for k in r)+3; pre = {}
    for r in res_list:
        for (m, l, b) in r:
            if (m, l, b) in pre: continue
            if m is None: pre[(m, l, b)] = None; continue
            A, B = qtm(l, m); In = V**b*V2**m*pdm(l, m); cf = fmpq((2*l+1)*(-1)**m)*fmpq(math.factorial(l-m), math.factorial(l+m))**2
            pre[(m, l, b)] = (cf, In, V**b*A, V**b*B, A, B, V2**m*pdm(l, m))
    em, ep = (-cb).exp(), cb.exp(); m1 = []                                         # m1[n] = int_1^inf y^n e^{-cy}
    for n in range(NB+1): m1.append((em+(n*m1[n-1] if n else 0))/cb)
    ser = lambda v: arb_series(v, NT+1)
    def evalp(p, X):
        s = ser([0])
        for i in range(p.degree(), -1, -1): s = s*X+ser([arb(p[i])])
        return s
    pows_needed = max(max(C[0].degree(), C[1].degree()) for r in res_list for C in r.values())
    def integrand(s0):
        """series in (s - s0); s0 a ball: then the last coefficient encloses the Taylor remainder"""
        E = s0.exp(); fac = arb(1); co = []
        for i in range(NT+1): co.append(E/fac); fac *= i+1
        E = ser(co); X = E+1; XP = [ser([1])]
        for i in range(max(NB, pows_needed)+2): XP.append(XP[-1]*X)
        Lam = (E+2).log()-ser([s0, 1]); dec = (X*(-cb)).exp()
        e1 = ((E*(-cb)).exp()*(-1)).integral()+ser([E1(cb*s0.exp())]); w2 = (X+1)*cb
        e2 = ((w2*(-1)).exp()*(-1)*(E/(X+1))).integral()+ser([E1(w2[0])])
        e1, e2 = e1*em, e2*ep                                                     # int_x^inf e^{-cy}/(y-1), /(y+1)
        U = []; h = [(e1-e2)*arb(.5), (e1+e2)*arb(.5)]; Gn = []                     # U_n = int_x^inf y^n e^{-cy}, h_n with 1/(y^2-1), G_n with Lam
        for n in range(NB+1):
            U.append((XP[n]*dec+(U[n-1]*n if n else ser([0])))/cb)
            if n >= 2: h.append(h[n-2]+U[n-2])
            Gn.append((XP[n]*dec*Lam+(Gn[n-1]*n if n else ser([0]))-h[n]*2)/cb)
        ev = lambda p, T: sum((T[i]*arb(p[i]) for i in range(p.degree()+1) if p[i] != 0), ser([0]))
        L1 = [m1[n]-U[n] for n in range(NB+1)]; J = {}; QX = {}
        for key, v in pre.items():
            m, l, b = key
            if m is None: J[key] = ser([m1[b]]); continue
            cf, In, A, B, A0, B0, P0 = v
            if (m, l) not in QX: QX[(m, l)] = (ev(A0, XP)*Lam+ev(B0, XP), ev(P0, XP))
            qx, px = QX[(m, l)]; J[key] = (qx*ev(In, L1)+px*(ev(A, Gn)+ev(B, U)))*arb(cf)
        lx = Lam/X; wt = dec*E
        return [sum(((ev(C[0], XP)+ev(C[1], XP)*lx)*J[k] for k, C in r.items()), ser([0]))*wt for r in res_list]
    memo = {}
    def inner_at(sv):
        """J1 = int_1^x y^b (y^2-1)^m P^(m) e^{-cy}, J2 = int_x^inf y^b Qt e^{-cy} at one point s (Fraction), all keys"""
        if sv in memo: return memo[sv]
        s0 = arb(sv.numerator)/sv.denominator; E = s0.exp(); X = E+1; Lam = (E+2).log()-s0; dec = (-cb*X).exp(); e1, e2 = (cb*E).expint(1)*em, (cb*(X+1)).expint(1)*ep
        U, G, h, xp = [], [], [(e1-e2)/2, (e1+e2)/2], [arb(1)]
        for n in range(NB+1):
            U.append((xp[n]*dec+(n*U[n-1] if n else 0))/cb)
            if n >= 2: h.append(h[n-2]+U[n-2])
            G.append((xp[n]*dec*Lam+(n*G[n-1] if n else 0)-2*h[n])/cb); xp.append(xp[n]*X)
        dot = lambda p, T: sum((T[i]*arb(p[i]) for i in range(p.degree()+1) if p[i] != 0), arb(0)); r = {}
        for key, v in pre.items():
            if v is not None: r[key] = (dot(v[1], [m1[n]-U[n] for n in range(NB+1)]), dot(v[2], G)+dot(v[3], U))
        if len(memo) > 3: memo.clear()
        memo[sv] = r; return r
    qexp = {}
    def q_large(l, m, X, XI):
        """(x^2-1)^m Q_l^(m) for x >= 2.25 from Q_l = sum_i q_i x^{-i-1}, q_i = (1/2) int P_l eta^i, |q_i| <= 1; constant bound for the tail and its derivatives through a ball"""
        if (l, m) not in qexp:
            qexp[(l, m)] = [(i, mom(PL[l]*V**i)*fmpq(1, 2)*fmpq((-1)**m*math.factorial(i+m), math.factorial(i))) for i in range(l, l+2*IT, 2)]
        r = ser([0]); lst = qexp[(l, m)]
        for i, q in reversed(lst): r = r*XI*XI+ser([arb(q)])
        return r*XI**(l+1+m)*(X*X-1)**m
    AB = lambda P: [abs(arb(P[i])) for i in range(P.degree()+1)]
    va = lambda P, X: sum((v*X**i for i, v in enumerate(AB(P))), arb(0))
    absc = {}
    def left_bound(b0, b1):
        """the part rho of the integrand that the expansions in 1/x omit. For complex s within 1/8 of [b0,b1]: xL <= Re x <= |x| <= xU. Cauchy with radius twice the
        half width (<= 1/8): the Taylor remainder of rho on the panel is at most 3 sup|rho|. Majorants: absolute values of all coefficients."""
        xL = (1+(b0-arb('0.125')).exp()*arb('0.99')).lower(); xU = (1+(b1+arb('0.125')).exp()).upper(); xL, xU = arb(xL), arb(xU); wt = (-cb*xL).exp()*xU; QB = {}; JB = {}; res = []
        for key, v in pre.items():
            m, l, b = key
            if v is None: JB[key] = (abs(m1[b]), arb(0)); continue
            cf, In, A, B, A0, B0, P0 = v; i0 = l+2*IT; g = (xU*xU+1)**m
            if (m, l) not in QB:
                q_large(l, m, ser([arb(5)]), ser([arb(1)/5])) if (l, m) not in qexp else None
                tq = 2*arb(i0+m)**m*xL**(-(i0+1+m)); QB[(m, l)] = (sum((abs(arb(q))*xL**(-(i+1+m)) for i, q in qexp[(l, m)]), arb(0))+tq, tq, va(P0, xU))
            qB, tq, pB = QB[(m, l)]; j1 = xU*va(In, xU)*(-cb).exp(); n = b+2*m
            tail = arb('1.1')**n*(arb(2*n)/(cb*arb('0.98'))+1)**n*3/cb*(-cb*xL*arb('0.49')).exp()            # int |y|^b |y^2-1|^m e^{-c Re y} |dy| over the rest of the path
            JB[key] = (abs(arb(cf))*(qB*g*j1+pB*qB*tail), abs(arb(cf))*(tq*g*j1+pB*tq*tail))
        for r in res_list:
            t = arb(0)
            for k, C in r.items():
                D = sum((v*(xU**(n-2*IT) if n >= 2*IT else xL**(n-2*IT)) for n, v in enumerate(AB(C[2]))), arb(0)); rm = va(C[3], xU)*xL**(-(2*IT+2))*arb('1.35')
                t += (D*JB[k][1]+rm*(JB[k][0]+JB[k][1]))*wt
            res.append((3*t).upper())
        return res
    def ends():
        """s < -46: every logarithm (Lam, E1) grows at most like |s|/43, two at most; s > 5: majorants as above, decreasing in x"""
        s0 = arb(-46); E = s0.exp(); X = 1+E; Lam = (E+2).log()-s0; IN = inner_at(Fraction(-46)); lo = []; hi = []
        for r in res_list:
            t = arb(0); u = arb(0)
            for k, C in r.items():
                m, l, b = k; v = pre[k]
                if v is None: j = abs(m1[b])
                else:
                    cf, In, A, B, A0, B0, P0 = v; tj = sum((v2*(arb(2)/cb*Lam*arb(math.factorial(i))*3/cb**i+m1[i]*0+arb(math.factorial(i))*3/cb**(i+1)) for i, v2 in enumerate(AB(A))), arb(0))+sum((v2*m1[i] for i, v2 in enumerate(AB(B))), arb(0))
                    j = abs(arb(cf))*((va(A0, X)*Lam+va(B0, X))*abs(IN[k][0])+va(P0, X)*(abs(IN[k][1])+E*tj))
                t += (va(C[0], X)+va(C[1], X)*Lam)*j
            lo.append((t*E*(-cb).exp()*arb('1.3')).upper())
        up = left_like(arb(5)); return [(a+b).upper() for a, b in zip(lo, up)]
    def left_like(sv):
        X = 1+sv.exp(); wt = (-cb*X).exp()*X; res = []; deg = 0
        for r in res_list:
            t = arb(0)
            for k, C in r.items():
                m, l, b = k; v = pre[k]
                if v is None: j = abs(m1[b])
                else:
                    cf, In, A, B, A0, B0, P0 = v; q_large(l, m, ser([arb(5)]), ser([arb(1)/5])) if (l, m) not in qexp else None
                    qB = (sum((abs(arb(q))*X**(-(i+1+m)) for i, q in qexp[(l, m)]), arb(0))+2*arb(l+2*IT+m)**m*X**(-(l+2*IT+1+m)))*X**(2*m); n = b+2*m+l+m
                    j = abs(arb(cf))*(qB*sum((v2*m1[i] for i, v2 in enumerate(AB(In))), arb(0))+va(P0, X)*qB*(arb(2*n)/cb+1)**n*2/cb*(-cb*X/2).exp())
                D = sum((v2*X**(n-2*IT) for n, v2 in enumerate(AB(C[2]))), arb(0))+va(C[3], X)*X**(-(2*IT+2))*arb('1.1'); deg = max(deg, C[2].degree()-2*IT+3*(m or 0)+l+2); t += D*j
            res.append((t*wt*4/cb).upper())
        assert X*cb/2 > deg                                                        # beyond s = 5 the majorant falls at least like e^{-c x/2}
        return res
    def wide_last(p, q):
        """enclosures of the coefficient NT of the integrand on s in [p, q], and bounds of the parts left out (large x)"""
        b0 = arb(p.numerator)/p.denominator; b1 = arb(q.numerator)/q.denominator; s0 = b0.union(b1); JA, JB = inner_at(p), inner_at(q); big = b0.exp()+1 > arb('2.25')
        E = s0.exp(); fac = arb(1); co = []
        for i in range(NT+1): co.append(E/fac); fac *= i+1
        E = ser(co); X = E+1; dec = (X*(-cb)).exp(); XP = [ser([1])]
        for i in range(max(NB, pows_needed)+2): XP.append(XP[-1]*X)
        XI = ser([1])/X; Lam = None if big else (E+2).log()-ser([s0, 1]); ev = lambda P, T: sum((T[i]*arb(P[i]) for i in range(P.degree()+1) if P[i] != 0), ser([0]))
        J, QX = {}, {}; wt = dec*E; x0 = X[0]; out = [arb(0)]*len(res_list); left = [arb(0)]*len(res_list)
        for key, v in pre.items():
            m, l, b = key
            if v is None: J[key] = (ser([m1[b]]), arb(0)); continue
            cf, In, A, B, A0, B0, P0 = v
            if (m, l) not in QX: QX[(m, l)] = (q_large(l, m, X, XI) if big else ev(A0, XP)*Lam+ev(B0, XP), ev(P0, XP))
            qx, px = QX[(m, l)]; ja, jb = JA[key], JB[key]
            j1 = (ev(In, XP)*wt).integral()+ser([ja[0].union(jb[0])]); j2 = (XP[b]*qx*wt*(-1)).integral()+ser([ja[1].union(jb[1])])
            J[key] = ((qx*j1+px*j2)*arb(cf), arb(0))
        lx = None if big else Lam*XI; xi2 = None
        for i, r in enumerate(res_list):
            acc = ser([0]); lf = arb(0)
            for k, C in r.items():
                if big:
                    D = sum((arb(C[2][n])*(XP[n-2*IT] if n >= 2*IT else XI**(2*IT-n)) for n in range(C[2].degree()+1) if C[2][n] != 0), ser([0]))
                else: D = ev(C[0], XP)+ev(C[1], XP)*lx
                acc += D*J[k][0]
            out[i] = (acc*wt)[NT]
        return out, (left_bound(b0, b1) if big else left)
    def arb_poly_abs(P, x0): return sum((arb(P[i])*x0.upper()**i for i in range(P.degree()+1)), arb(0))
    tot = [arb(0) for _ in res_list]; cuts = [Fraction(i) for i in range(-46, -9)]+[Fraction(i, 2) for i in range(-18, -8)]+[Fraction(i, 4) for i in range(-16, -4)]+[Fraction(i, 16) for i in range(-16, 4)]+[Fraction(i, 8) for i in range(2, 41)]
    def panel(p, q):
        c0 = arb((p+q).numerator)/(2*(p+q).denominator); r = arb((q-p).numerator)/(2*(q-p).denominator); mid = integrand(c0); wide, left = wide_last(p, q); out = []; mem()
        for i in range(len(res_list)):
            v = sum((2*mid[i][n]*r**(n+1)/(n+1) for n in range(0, NT, 2)), arb(0)); R = (abs(wide[i]).upper()*2*r**(NT+1)/(NT+1)).upper(); e = (left[i]*b_len(p, q)).upper(); out.append((v, R, e))
        return out
    todo = list(zip(cuts, cuts[1:])); done = {}
    for rnd in range(5):                                                         # split every panel whose remainder is not small against the result
        for pq in todo: done[pq] = panel(*pq)
        ref = [abs(float(sum((d[i][0] for d in done.values()), arb(0)).mid())) for i in range(len(res_list))]; todo = []
        for pq in list(done):
            if any(float(done[pq][i][1]) > 1e-9*ref[i] for i in range(len(res_list))) and rnd < 4: p, q = pq; del done[pq]; todo += [(p, (p+q)/2), ((p+q)/2, q)]
        if not todo: break
    outer.info = 'panels %d rounds %d remainder %.1e omitted %.1e' % (len(done), rnd+1, max(float(sum((d[i][1] for d in done.values()), arb(0)).upper())/ref[i] for i in range(len(res_list))), max(float(sum((d[i][2] for d in done.values()), arb(0)).upper())/ref[i] for i in range(len(res_list))))
    for d in done.values():
        for i, (v, R, e) in enumerate(d): R = (R+e).upper(); tot[i] += v+(-arb(R)).union(arb(R))
    en = ends(); outer.ends = [float(v) for v in en]
    for i in range(len(tot)): tot[i] += (-arb(en[i])).union(arb(en[i]))
    return tot
def b_len(p, q): return arb((q-p).numerator)/(q-p).denominator
def check(name, U, L):
    d = json.load(open(name)); fr = lambda v: (lambda F: fmpq(F.numerator, F.denominator))(Fraction(repr(v)) if isinstance(v, float) else Fraction(v))
    al, R = fr(d['al']), fr(d['R']); k = R/2; P = [NUL]*3
    for (a, b, c, g, u), v in zip(d['terms'], d['c']):
        q = x**a*e**b*y**c*f**g; P[u] = P[u]+(q if (a, b) == (c, g) else q+ex(q))*fr(v)
    psi = Sum({(u, 0, 0): p for u, p in enumerate(P) if p != 0}); chi0 = apply_h(P, al, k, fmpq(0)); chiL = apply_h(P, al, k, fr(L))
    F = [product(psi, psi, 0), product(psi, chi0, 0), product(chiL, chiL, 1), product(psi, chiL, 0)]
    v = outer([reduce(average(g)) for g in F], 2*al); kb = arb(k)
    up = v[1]/(kb**2*v[0]); return up, (v[2]/(kb*v[3])), v
if __name__ == '__main__':
    data = {json.loads(l)['n']: json.loads(l) for l in open(sys.argv[1])}; coef = sys.argv[2]; bad = 0
    for n in map(int, sys.argv[3:]):
        t0 = time.time(); D = data[n]
        if 'z2' in D:                                                             # second level: int rho chi^2 < k int psi chi at z2
            up, q, v = check('%s/h2s_%03d.json' % (coef, n), 0, D['z2']); ok = bool(q < 1) and bool(v[3] > 0) and bool(v[0] > 0)
            print('RESULT B second level n=%d z2 %.4f ratio %s (< 1) %s time %.0fs' % (n, D['z2'], q.str(12), 'OK' if ok else 'FAIL', time.time()-t0), flush=True)
        else:
            up, q, v = check('%s/h2_%03d.json' % (coef, n), D['U'], D['L']-2e-6); ok = bool(up <= arb(D['U'])+arb('1e-9')) and bool(q < 1) and bool(v[3] > 0) and bool(v[0] > 0)
            print('RESULT B n=%d R=%.6f E(psi) %s <= U %.9f ; ratio at L-2e-6: %s (< 1) %s time %.0fs mem %.0f' % (n, n/64, up.str(12), D['U'], q.str(12), 'OK' if ok else 'FAIL', time.time()-t0, mem()), flush=True)
        bad += not ok; print('  ends', ['%.1e' % v for v in outer.ends], 'widths', ['%.1e' % float(w.rad()) for w in v], outer.info, flush=True)
    print('RESULT B total', 'OK' if not bad else 'FAIL %d' % bad)
