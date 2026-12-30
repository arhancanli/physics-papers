# Middle region, program B: direct evaluation at single points R (no matrices, no polynomials in R): phi_R and u = -R dphi_R/dR are formed as exact rational polynomials, zeta = (H-q)u + (T-s)phi from its DEFINITION
# (program A uses the identity zeta = -(R d_R + 1) r instead). Angle kept as a variable t = m cos(phi), Neumann expansion with all m (constants of code/h2_engine_B.py); the operators are written again; own evaluation: outer integral by the trapezoidal rule in s = ln(xi1-1),
# two interleaved grids; the difference of the two grids is printed. High precision, but no enclosure of the quadrature error.
# usage: engine_N.py fam.json R1,R2,.. out.jsonl      or   engine_N.py -ion ion.json R:z,R:z,.. out.jsonl
import sys, os, json, time, resource; from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import math, h2_engine_B as K
from flint import arb, arb_mat, fmpq, fmpq_poly, ctx
LIM = float(os.environ.get('MEMLIM', '95e6')); PREC = 440
def mem():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*(1 if sys.platform == 'darwin' else 1024)
    if m > LIM: print('RESULT stopped by own memory limit', m, 'FAIL', flush=True); sys.exit(3)
    return m/1e6
K.mem = mem
while len(K.PL) < 90: n = len(K.PL)-1; K.PL.append((K.PL[n]*K.V*(2*n+1)-K.PL[n-1]*n)*fmpq(1, n+1)); K.WW.append((K.WW[n]*K.V*(2*n+1)-K.WW[n-1]*n)*fmpq(1, n+1))
fr = lambda v: (lambda F: fmpq(F.numerator, F.denominator))(Fraction(repr(v)) if isinstance(v, float) else Fraction(v))
# A function is a sum of components (se, sf): sum_u rho^u P_u(x,e,y,f) p(se e) p(sf f) e^{-al(x+y)}; the polynomial p of degree J stays a factor. After operators the key is (w, d1, d2, i, g):
# rho^w / (D1^d1 D2^d2) * d^i/de^i p(se e) * d^g/df^g p(sf f)
RG = K.RG; x, e, y, f, t = K.x, K.e, K.y, K.f, K.t; HP = {}
def hpoly(kind):
    """d^i/dv^i p(s v) * d^j/dv^j p(s' v) as a polynomial in v, kind = (i, s, j, s')"""
    if kind not in HP:
        def one(i, s):
            q = fmpq_poly([c*s**n for n, c in enumerate(hpoly.p)])
            for _ in range(i): q = q.derivative()
            return q
        i, s, j, r = kind; HP[kind] = one(i, s)*one(j, r)
    return HP[kind]
def family(d):
    """list over i of {(se, sf): [P_u]}"""
    hpoly.p = [fr(c) for c in d['pJ']]; HP.clear(); out = []; U = max(w[5] for w in d['terms'])
    for row in d['C']:
        C = {}
        for (ty, a, b, c, g, u), v in zip(d['terms'], row):
            v = fr(v); sg = (-1)**(b+g); m1, m2 = x**a*e**b*y**c*f**g*v, x**c*e**g*y**a*f**b*v
            for key, q in ((((1, -1), m1+m2*sg), ((-1, 1), m1*sg+m2)) if ty == 0 else (((1, 1), m1+m2), ((-1, -1), (m1+m2)*sg))): L = C.setdefault(key, [K.NUL]*(U+1)); L[u] = L[u]+q
        out.append(C)
    return out
def comb(L, c):
    o = {}
    for F, w in zip(L, c):
        for key, P in F.items(): Q = o.setdefault(key, [K.NUL]*len(P)); o[key] = [q+p*w for q, p in zip(Q, P)]
    return o
def tosum(F): return {key: {(u, 0, 0, 0, 0): p for u, p in enumerate(P) if p != 0} for key, P in F.items()}
def plus(A, B, c=1):
    o = {k: dict(v) for k, v in A.items()}
    for key, G in B.items():
        T = o.setdefault(key, {})
        for k, p in G.items(): T[k] = T.get(k, K.NUL)+p*c
    return o
def hamil(F, al, k, z):
    """k^2 (H - z) applied to F, H = T + V; for k = 0, z = 0 this is k^2 T"""
    o = {}
    for key, P in F.items():
        T = o.setdefault(key, {})
        def ad(w, p):
            if p != 0: T[w] = T.get(w, K.NUL)+p
        for u, p in enumerate(P):
            if p == 0: continue
            for el in (0, 1):                                                       # electron 1: variables x, e ; electron 2: y, f
                X, Y, X2, Y2, ix, iy = (x, e, y, f, 0, 1) if el == 0 else (y, f, x, e, 2, 3); d1, d2 = (1, 0) if el == 0 else (0, 1); K_ = lambda w, i: (w, d1, d2, i, 0) if el == 0 else (w, d1, d2, 0, i)
                px = p.derivative(ix)-p*al; pe = p.derivative(iy); wX, wY = X**2-1, 1-Y**2; lx = (wX*px).derivative(ix)-wX*px*al
                ad(K_(u, 0), (lx+wY*pe.derivative(iy)-2*Y*pe)*fmpq(-1, 2)-2*k*X*p); ad(K_(u, 1), (2*wY*pe-2*Y*p)*fmpq(-1, 2)); ad(K_(u, 2), wY*p*fmpq(-1, 2))
                if u: g1 = (2*X*wX-2*X2*Y*Y2*wX-2*X*t)*fmpq(-u, 2); g2 = (2*Y*wY-2*X*X2*Y2*wY+2*Y*t)*fmpq(-u, 2); ad(K_(u-2, 0), g1*px+g2*pe); ad(K_(u-2, 1), g2*p)      # -(1/2) grad(rho^u).grad
            if u: ad((u-2, 0, 0, 0, 0), p*(-u*(u+1)))
            if k != 0 or z != 0: ad((u-1, 0, 0, 0, 0), k*p); ad((u, 0, 0, 0, 0), (k/2-k*k*z)*p)
    return o
def inner(A, B, sh):
    """integrand of 2 * (components of A with se = +) * B * rho^sh * D1 D2, averaged over the angle: {(m, dl, HE, HF): polynomial}"""
    D1, D2 = x**2-e**2, y**2-f**2; col = {}
    for (se, sf), FA in A.items():
        if se < 0: continue                                                        # inversion: factor 2
        for (re, rf), FB in B.items():
            for (w, i, j, a, g), p in FA.items():
                for (v, i2, j2, a2_, g2), q in FB.items():
                    m = p*q; I, J = i+i2, j+j2; HE, HF = (a, se, a2_, re), (g, sf, g2, rf)
                    if J == 2: m = K.ex(m*D1); HE, HF = HF, HE; dl = 1
                    else: dl = 1 if I == 2 else 0; m = m*(D2 if J == 0 else 1)*(D1 if I == 0 else 1)
                    c = (w+v+sh, dl, HE, HF); col[c] = col.get(c, K.NUL)+m
    out = {}
    for (s, dl, HE, HF), p in col.items():
        if p == 0: continue
        j = (s+1)//2 if s % 2 else s//2; assert j >= 0; q = p*(K.a2-2*t)**j; byn = {}                 # rho^s = (a2 - 2t)^j (/ rho)
        for (a, b, c, d, n), v in q.to_dict().items(): byn.setdefault(n, {})[(a, b, c, d, 0)] = v
        for n, dd in byn.items():
            r = RG.from_dict(dd)
            for m, tau in K.cosmean(n).items():
                if s % 2: key = (m, dl, HE, HF); r2 = r*K.MM**((n-m)//2)*tau
                elif m == 0: key = (None, dl, HE, HF); r2 = r*K.MM**(n//2)*tau
                else: continue
                out[key] = out.get(key, K.NUL)+r2
    return out
def shrink(avg):
    """eta integrals with the factors p: {(m, l, b): (C0, C1)}, integrand e^{-c x}(C0 + C1 Lam/x) J_{m,l,b}(x)"""
    res = {}; V = K.V; legs = {}; my = {}; big = {}
    def leg(m, l):
        if (m, l) not in legs: mm = m or 0; legs[m, l] = (K.pdm(l, mm) if m is not None else fmpq_poly([1]))*fmpq_poly([1, 0, -1])**mm
        return legs[m, l]
    def red(m, l, b, HE, dl):                                                       # int leg e^b hE (dl=0), or int leg e^b hE/(x^2-e^2) = c0 + c1 Lam/x
        key = (m, l, b, HE, dl)
        if key not in big:
            h = leg(m, l)*V**b*hpoly(HE)
            if dl == 0: big[key] = (fmpq_poly([K.mom(h)]), fmpq_poly([0]))
            else:                                                                  # even part of h: h_i eta^i/(x^2-eta^2) with I_0 = Lam/x, I_{i+2} = x^2 I_i - 2/(i+1): c1 = h_even(x), c0 = -sum_i 2/(i+1) sum_{n>i+1} h_n x^{n-i-2}
                n = h.degree()+1; co = [fmpq(0)]*max(n, 1)
                for i in range(0, n, 2):
                    for q in range(i+2, n, 2): co[q-i-2] -= h[q]*fmpq(2, i+1)
                big[key] = (fmpq_poly(co), fmpq_poly([h[i] if i % 2 == 0 else fmpq(0) for i in range(n)]))
        return big[key]
    for (m, dl, HE, HF), p in avg.items():
        if p == 0: continue
        cols = {}
        for (a, b, c, d, _), v in p.to_dict().items(): cols.setdefault((c, b), []).append((a, d, v))
        dm = max(d for c in cols.values() for _, d, _ in c); mm = m or 0; hF = hpoly(HF)
        for l in ([0] if m is None else range(mm, dm+hF.degree()+mm+1)):
            if (m, l, HF) not in my or len(my[m, l, HF]) <= dm: w = leg(m, l)*hF; my[m, l, HF] = [K.mom(w*V**d) for d in range(dm+1)]
            M = my[m, l, HF]
            for (c, b), lst in cols.items():
                row = {}
                for a, d, v in lst:
                    if M[d] != 0: row[a] = row.get(a, fmpq(0))+v*M[d]
                if not row: continue
                pa = fmpq_poly([row.get(i, fmpq(0)) for i in range(max(row)+1)])
                if pa == 0: continue
                c0, c1 = red(m, l, b, HE, dl); o = res.get((m, l, c), (fmpq_poly([0]),)*2); res[m, l, c] = (o[0]+pa*c0, o[1]+pa*c1)
    return {k: v for k, v in res.items() if v[0] != 0 or v[1] != 0}
def quad(R_, c):
    """values of all integrals: trapezoidal rule, step 1/6, two interleaved grids"""
    ctx.prec = PREC; keys = sorted({k for r in R_ for k in r}, key=lambda k: (-1 if k[0] is None else k[0], k[1], k[2])); cb = arb(c); V, V2 = K.V, K.V2; IN, QA, QB, cf, Q0, P0 = [], [], [], [], {}, {}
    for (m, l, b) in keys:
        if m is None: IN.append(V**b); QA.append(fmpq_poly([0])); QB.append(fmpq_poly([0])); cf.append(None); continue
        if (m, l) not in Q0: Q0[m, l] = K.qtm(l, m); P0[m, l] = V2**m*K.pdm(l, m)
        A, B = Q0[m, l]; IN.append(V**b*P0[m, l]); QA.append(V**b*A); QB.append(V**b*B); cf.append(arb(fmpq((2*l+1)*(-1)**m)*fmpq(math.factorial(l-m), math.factorial(l+m))**2))
    n = max(p.degree() for L in (IN, QA, QB) for p in L)+1; mat = lambda L, w: arb_mat(len(L), w, [arb(p[i]) for p in L for i in range(w)]); MI, MA, MB = mat(IN, n), mat(QA, n), mat(QB, n)
    ml = sorted(Q0); w2 = max(max(p.degree() for q in Q0.values() for p in q), max(p.degree() for p in P0.values()))+1; HA, HB, HP = mat([Q0[k][0] for k in ml], w2), mat([Q0[k][1] for k in ml], w2), mat([P0[k] for k in ml], w2); pos = {k: i for i, k in enumerate(ml)}
    z = (fmpq_poly([0]),)*2; dg = max(max(p.degree() for p in v) for r in R_ for v in r.values())+1; CM = [(mat([r.get(k, z)[0] for k in keys], dg), mat([r.get(k, z)[1] for k in keys], dg)) for r in R_]; mem(); m1 = []; em, ep = (-cb).exp(), cb.exp()
    for i in range(n): m1.append((em+(i*m1[i-1] if i else 0))/cb)
    col = lambda L: arb_mat(len(L), 1, L); big = max(n, w2, dg)
    def f(s):
        E = s.exp(); X = E+1; Lam = (E+2).log()-s; dec = (-cb*X).exp(); e1, e2 = (cb*E).expint(1)*em, (cb*(X+1)).expint(1)*ep; xp = [arb(1)]
        for i in range(big): xp.append(xp[-1]*X)
        U, G, h = [], [], [(e1-e2)/2, (e1+e2)/2]
        for i in range(n):
            U.append((xp[i]*dec+(i*U[i-1] if i else 0))/cb)
            if i >= 2: h.append(h[i-2]+U[i-2])
            G.append((xp[i]*dec*Lam+(i*G[i-1] if i else 0)-2*h[i])/cb)
        a = MI*col([p-q for p, q in zip(m1, U)]); b = MA*col(G); b2 = MB*col(U); v = col(xp[:w2]); qa, qb, qp = HA*v, HB*v, HP*v; J = []; vx = col(xp[:dg]); lx = Lam/X; full = MI*col(m1) if any(k[0] is None for k in keys) else None
        for i, k in enumerate(keys):
            if k[0] is None: J.append(full[i, 0]); continue
            j = pos[k[0], k[1]]; J.append(cf[i]*((qa[j, 0]*Lam+qb[j, 0])*a[i, 0]+qp[j, 0]*(b[i, 0]+b2[i, 0])))
        out = []
        for c0, c1 in CM: p, q = c0*vx, c1*vx; out.append(sum(((p[i, 0]+q[i, 0]*lx)*J[i] for i in range(len(keys))), arb(0))*dec*E)
        return out
    top = math.log(110/float(cb)+3); S = [[arb(0)]*len(R_) for _ in range(2)]; j = -56*12; N = 0
    while j/12 < top: v = f(arb(j)/12); g = S[j % 2]; S[j % 2] = [p+q for p, q in zip(g, v)]; j += 1; N += 1
    out = []
    for p, q in zip(*S): out.append(((p+q)/12, float(abs((p-q)/6).upper())))
    quad.info = (N, len(keys), n, dg, max(float(v.rad().upper()) for v, _ in out)); return out
def node(F, d, R):
    """all quantities at one R (Fraction)"""
    t0 = time.time(); al = fr(d['al']); rq = fmpq(R.numerator, R.denominator); tau = rq-fr(d['Rc']); k = rq/2; nf = len(F); P = comb(F, [tau**i for i in range(nf)]); Pu = comb(F, [(-rq*i*tau**(i-1) if i else fmpq(0)) for i in range(nf)]); psi, uu = tosum(P), tosum(Pu)
    Tp, Hp = hamil(P, al, fmpq(0), fmpq(0)), hamil(P, al, k, fmpq(0)); one = [(psi, psi), (psi, Tp), (psi, Hp), (uu, Hp), (psi, uu), (uu, uu)]
    v = quad([shrink(inner(g, w, 0)) for g, w in one], 2*al); info1 = quad.info; N = v[0][0]; T, q = v[1][0]/N/arb(k)**2, v[2][0]/N/arb(k)**2; qr, sr = fmpq(round(float(q.mid())*10**14), 10**14), fmpq(round(float(T.mid())*10**8), 10**8)
    r = plus(Hp, psi, -k*k*qr); Hu = hamil(Pu, al, k, qr); z = plus(plus(Hu, Tp), psi, -k*k*sr); mem(); w = quad([shrink(inner(g, g, 1)) for g in (r, z)], 2*al)
    s = lambda a: a.mid().str(40, radius=False); kb = arb(k)
    return {'R': str(R), 'q': str(qr), 's': str(sr), 'N': s(N), 'T': s(T), 'H': s(q), 'Hu': s(v[3][0]/N/kb**2), 'pu': s(v[4][0]/N), 'uu': s(v[5][0]/N), 'eps': s(w[0][0]/kb**3/N), 'epz': s(w[1][0]/kb**3/N), 'grids': ['%.0e' % (e/float(abs(N).lower())) for _, e in v+w], 'info': [info1, quad.info], 'time': round(time.time()-t0), 'mem': round(mem())}
def ion_node(F, d, R, z):
    al = fr(d['al']); k = fmpq(R.numerator, R.denominator)/2; zq = fr(z); P = F[0]; psi = tosum(P); c = hamil(P, al, k, zq); v = quad([shrink(inner(*a)) for a in ((psi, psi, 0), (psi, c, 0), (c, c, 1))], 2*al); N = v[0][0]
    return {'R': str(R), 'z': z, 'form': ((v[2][0]/arb(k)-v[1][0])/N).mid().str(30, radius=False), 'grids': ['%.0e' % (e/float(abs(N).lower())) for _, e in v], 'mem': round(mem())}
if __name__ == '__main__':
    ion = sys.argv[1] == '-ion'; a = sys.argv[2:] if ion else sys.argv[1:]; d = json.load(open(a[0])); ctx.prec = PREC; F = family(d); worst = 0
    with open(a[2], 'w') as g:
        for w in a[1].split(','):
            o = ion_node(F, d, Fraction(w.split(':')[0]), w.split(':')[1]) if ion else node(F, d, Fraction(w)); g.write(json.dumps(o)+'\n'); g.flush(); worst = max([worst]+[float(x) for x in o['grids']]); print({k: (v[:18] if isinstance(v, str) else v) for k, v in o.items()}, flush=True)
    print('RESULT nodes B %s: %d points, largest difference of the two grids / N %.0e, mem %.0f %s' % (os.path.basename(a[0]), len(a[1].split(',')), worst, mem(), 'OK' if worst < 1e-15 else 'WIDE'), flush=True)
