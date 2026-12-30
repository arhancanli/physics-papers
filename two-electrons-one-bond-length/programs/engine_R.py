# Middle region, program B as an ENCLOSURE. Algebra of engine_N.py (operators, averages, eta integrals: exact rationals); new here: an error bound of the trapezoidal rule, output as balls, and forms that are polynomials in R.
# At a rational point R the raw integrals (no division) of phi = sum tau^i phi_i, u = -R dphi/dR, with FIXED quadratics q(tau), s(tau) (rational, file):
#   N = <phi,phi>, tT = <phi,That phi>, tH = <phi,k^2 H phi>, uH = <u,k^2 H phi>, pu = <phi,u>, uu = <u,u>, rr = int rho (k^2(H-q)phi)^2, zz = int rho (k^2 zeta)^2, zeta = (H-q)u+(T-s)phi.
# Degrees in tau: 6, 6, 7, 7, 6, 6, 14, 14: fifteen points determine them.
# Error bound: f(s) analytic in |Im s| < a, int |f(x+iy)| dx <= M there: |h sum f(jh) - int f| <= 2M/(e^{2 pi a/h}-1) (Trefethen, Weideman 2014, Theorem 5.1). M from majorants on cells of x.
# usage: engine_R.py fam.json qs.json R1,R2,.. out.jsonl   or   engine_R.py -ion ion.json z0 z1 a R1,.. out.jsonl    (z = z0 + z1 (R-a), rationals)
import sys, os, json, time, math; from fractions import Fraction
import engine_N as N; K = N.K
from flint import arb, arb_mat, arb_poly, fmpq, fmpq_poly, ctx
ctx.prec = N.PREC; HH = 24; LOW = -52                                           # step 1/HH, lower end of the sum
def hsup(m, l, HE):
    """sup over eta in [-1,1] of |P_l^(m) (1-eta^2)^m eta^b hE|: |P_l^(m)| <= (l+m)!/(2^m m! (l-m)!), |hE| <= sum of its coefficients"""
    h = N.hpoly(HE); mm = m or 0; return (fmpq(math.factorial(l+mm), 2**mm*math.factorial(mm)*math.factorial(l-mm)) if m is not None else fmpq(1))*sum((abs(h[i]) for i in range(h.degree()+1)), fmpq(0))
SH = fmpq_poly([1, 1])
def apos(p): q = p(SH); return fmpq_poly([abs(q[i]) for i in range(q.degree()+1)])   # coefficients in E = xi - 1, absolute values
def shrink(avg):
    """as engine_N.shrink, and majorants (M0, M1): |C0 + C1 Lam/x| <= M0(|E|) + M1(|E|) Lam(x-)/x-, x- <= Re x"""
    res = N.shrink(avg); maj = {}; V = K.V
    for (m, dl, HE, HF), p in avg.items():
        if p == 0: continue
        cols = {}
        for (a, b, c, d, _), v in p.to_dict().items(): cols.setdefault((c, b), []).append((a, d, v))
        dm = max(d for c in cols.values() for _, d, _ in c); mm = m or 0; hF = N.hpoly(HF); hE = N.hpoly(HE)
        for l in ([0] if m is None else range(mm, dm+hF.degree()+mm+1)):
            leg = (K.pdm(l, mm) if m is not None else fmpq_poly([1]))*fmpq_poly([1, 0, -1])**mm; w = leg*hF; M = [K.mom(w*V**d) for d in range(dm+1)]; sup = hsup(m, l, HE)
            for (c, b), lst in cols.items():
                row = {}
                for a, d, v in lst:
                    if M[d] != 0: row[a] = row.get(a, fmpq(0))+v*M[d]
                if not any(v != 0 for v in row.values()): continue
                pa = apos(fmpq_poly([row.get(i, fmpq(0)) for i in range(max(row)+1)])); o = maj.setdefault((m, l, c), [fmpq_poly([0]), fmpq_poly([0])])
                if dl == 0: o[0] += pa*abs(K.mom(leg*V**b*hE))
                else: o[1] += pa*sup
    return res, {k: maj[k] for k in res}
def quad(RM, c):
    """RM: list of (res, maj). Returns balls that contain the integrals over xi1 from 1 to infinity"""
    R_ = [r for r, _ in RM]; MJ = [m for _, m in RM]; keys = sorted({k for r in R_ for k in r}, key=lambda k: (-1 if k[0] is None else k[0], k[1], k[2])); V, V2 = K.V, K.V2; IN, QA, QB, cf, Q0, P0 = [], [], [], [], {}, {}; z0 = fmpq_poly([0])
    for (m, l, b) in keys:
        if m is None: IN.append(V**b); QA.append(z0); QB.append(z0); cf.append(None); continue
        if (m, l) not in Q0: Q0[m, l] = K.qtm(l, m); P0[m, l] = V2**m*K.pdm(l, m)
        A, B = Q0[m, l]; IN.append(V**b*P0[m, l]); QA.append(V**b*A); QB.append(V**b*B); cf.append(arb(fmpq((2*l+1)*(-1)**m)*fmpq(math.factorial(l-m), math.factorial(l+m))**2))
    n = max(p.degree() for L in (IN, QA, QB) for p in L)+1; mat = lambda L, w: arb_mat(len(L), w, [arb(p[i]) for p in L for i in range(w)]); MI, MA, MB = mat(IN, n), mat(QA, n), mat(QB, n); ml = sorted(Q0); pos = {k: i for i, k in enumerate(ml)}
    w2 = max([p.degree() for q in Q0.values() for p in q]+[p.degree() for p in P0.values()]+[0])+1; HA, HB, HP = mat([Q0[k][0] for k in ml], w2), mat([Q0[k][1] for k in ml], w2), mat([P0[k] for k in ml], w2); z = (z0, z0); dg = max(max(p.degree() for p in v) for r in R_ for v in r.values())+1
    CM = [(mat([r.get(k, z)[0] for k in keys], dg), mat([r.get(k, z)[1] for k in keys], dg)) for r in R_]; dm = max(max(p.degree() for p in v) for r in MJ for v in r.values())+1; GM = [(mat([r.get(k, z)[0] for k in keys], dm), mat([r.get(k, z)[1] for k in keys], dm)) for r in MJ]; N.mem(); col = lambda L: arb_mat(len(L), 1, L); big = max(n, w2, dg)
    def inner(E, cb):
        """a = int_1^X y^b P~ e^{-cy}, b = int_X^inf y^b Q~ e^{-cy} at X = 1+E, values of Q~, P~, Lam, e^{-cX}; full = int_1^inf"""
        X = E+1; Lam = (1+2/E).log(); dec = (-cb*X).exp(); em, ep = (-cb).exp(), cb.exp(); e1, e2 = (cb*E).expint(1)*em, (cb*(X+1)).expint(1)*ep; xp = [arb(1)]; m1 = []
        for i in range(big): xp.append(xp[-1]*X)
        U, G, h = [], [], [(e1-e2)/2, (e1+e2)/2]
        for i in range(n):
            m1.append((em+(i*m1[i-1] if i else 0))/cb); U.append((xp[i]*dec+(i*U[i-1] if i else 0))/cb)
            if i >= 2: h.append(h[i-2]+U[i-2])
            G.append((xp[i]*dec*Lam+(i*G[i-1] if i else 0)-2*h[i])/cb)
        a = MI*col([p-q for p, q in zip(m1, U)]); b = MA*col(G)+MB*col(U); v = col(xp[:w2]); return a, b, HA*v*Lam+HB*v, HP*v, Lam, dec, MI*col(m1), xp
    cb = arb(c)
    def f(s):
        E = s.exp(); a, b, qt, pt, Lam, dec, full, xp = inner(E, cb); vx = col(xp[:dg]); lx = Lam/(1+E); J = [full[i, 0] if k[0] is None else cf[i]*(qt[pos[k[0], k[1]], 0]*a[i, 0]+pt[pos[k[0], k[1]], 0]*b[i, 0]) for i, k in enumerate(keys)]; o = []
        for c0, c1 in CM: p, q = c0*vx, c1*vx; o.append(sum(((p[i, 0]+q[i, 0]*lx)*J[i] for i in range(len(keys))), arb(0))*dec*E)
        return o
    def cell(x0, x1, ka):
        """sup of |f(x+iy)| for x in [x0, x1], |y| <= arccos(ka): |E| <= e = e^{x1}, Re X >= X- = 1 + ka e^{x0}.
        |P~(X)| <= P~(1+e); |Q~(X)| <= ((e(e+2))/((ka e0)(ka e0+2)))^m |Q~(X-)| (integral formula for Q_l^(m), |X-t| >= Re X - t); |a(X)| <= e^{-c(1-ka)} a[c ka](1+e) (straight path); |b(X)| <= r^b' (horizontal path y = X + w: |y| <= r1 (Re), |y^2-1| <= r2 ((Re)^2-1))"""
        e0, e1_ = arb(x0).exp(), arb(x1).exp(); Em = ka*e0; ap = inner(e1_, cb*ka); lo = inner(Em, cb); r1 = (1+e1_)/(1+Em); r1 = arb(max(1., float(r1.upper()))*(1+1e-12)); r2 = arb(max(1., float((e1_*(e1_+2)/(Em*(Em+2))).upper()))*(1+1e-12)); sh = (-cb*(1-ka)).exp(); ep = [arb(1)]
        for i in range(dm): ep.append(ep[-1]*e1_)
        ve = col(ep[:dm]); lx = lo[4]/(1+Em); J = []
        for i, k in enumerate(keys):
            if k[0] is None: J.append(abs(lo[6][i, 0])); continue
            m, l, b = k; j = pos[m, l]; J.append(abs(cf[i])*(r2**m*abs(lo[2][j, 0])*sh*abs(ap[0][i, 0])+abs(ap[3][j, 0])*r1**b*r2**m*abs(lo[1][i, 0])))
        o = []
        for c0, c1 in GM: p, q = c0*ve, c1*ve; o.append((sum(((p[i, 0]+q[i, 0]*lx)*J[i] for i in range(len(keys))), arb(0))*lo[5]*e1_).upper())
        return o
    top = math.ceil((math.log(120/float(cb)+4))*4)/4; best = None; nout = len(RM)
    edges = [LOW+4*i for i in range(9)]+[-16+.5*i for i in range(24)]+[-4+.25*i for i in range(int((top+4)*4)+1)]; XE = 7.0
    for ka in ('0.85', '0.7', '0.55'):                                            # half width a = arccos(ka)
        kb = arb(ka); a = kb.acos(); M = [arb(0)]*nout; tails = [arb(0)]*nout
        for x0, x1 in zip(edges, edges[1:]): v = cell(x0, x1, kb); M = [p+q*(x1-x0) for p, q in zip(M, v)]
        x = top
        while x < XE: v = cell(x, x+.25, kb); tails = [p+q*.25 for p, q in zip(tails, v)]; x += .25
        deg = dm+max(k[1]+(k[0] or 0)*4+k[2] for k in keys)+4; assert cb*kb*arb(XE).exp() > 2*deg                # beyond XE the majorant falls faster than e^{-x}
        v = cell(XE-.25, XE, kb); w = cell(LOW-1, LOW, kb); tails = [p+q*2+r*2 for p, q, r in zip(tails, v, w)]     # below LOW: e^x times at most two logarithms: factor 2 of the last cell of length 1
        g = 2/((2*arb.pi()*a*HH).exp()-1); e = [((p+t)*g+2*t).upper() for p, t in zip(M, tails)]                  # quadrature error; omitted part of the sum and of the integral on the real line: 2 tails
        best = e if best is None else [min(p, q, key=float) for p, q in zip(best, e)]
    S = [arb(0)]*nout; j = LOW*HH; cnt = 0
    while j <= top*HH: S = [p+q for p, q in zip(S, f(arb(j)/HH))]; j += 1; cnt += 1
    out = [p/HH+(-e).union(e) for p, e in zip(S, map(arb, best))]; quad.info = (cnt, len(keys), n, dg); quad.err = [float(e) for e in best]; return out
def ball(v): return [v.mid().str(60, radius=False), float(v.rad().upper())*(1+1e-10)+10.**-55*abs(float(v.mid()))]
def qpoly(L, tau): return sum((N.fr(c)*tau**i for i, c in enumerate(L)), fmpq(0))
def node(F, d, Q, R):
    t0 = time.time(); al = N.fr(d['al']); rq = fmpq(R.numerator, R.denominator); tau = rq-N.fr(d['Rc']); k = rq/2; nf = len(F); q, s = qpoly(Q['q'], tau), qpoly(Q['s'], tau); P = N.comb(F, [tau**i for i in range(nf)]); Pu = N.comb(F, [(-rq*i*tau**(i-1) if i else fmpq(0)) for i in range(nf)]); psi, uu = N.tosum(P), N.tosum(Pu)
    Tp, Hp = N.hamil(P, al, fmpq(0), fmpq(0)), N.hamil(P, al, k, fmpq(0)); r = N.plus(Hp, psi, -k*k*q); z = N.plus(N.plus(N.hamil(Pu, al, k, q), Tp), psi, -k*k*s)
    v = quad([shrink(N.inner(g, w, 0)) for g, w in ((psi, psi), (psi, Tp), (psi, Hp), (uu, Hp), (psi, uu), (uu, uu))], 2*al); e = list(quad.err); i1 = quad.info; w = quad([shrink(N.inner(g, g, 1)) for g in (r, z)], 2*al); e += quad.err
    return dict(zip(('N', 'tT', 'tH', 'uH', 'pu', 'uu', 'rr', 'zz'), map(ball, v+w)), R=str(R), quad=['%.0e' % x for x in e], info=[i1, quad.info], time=round(time.time()-t0), mem=round(N.mem()))
def ion(F, d, z0, z1, a, R):
    al = N.fr(d['al']); rq = fmpq(R.numerator, R.denominator); k = rq/2; z = z0+z1*(rq-a); P = F[0]; psi = N.tosum(P); c = N.hamil(P, al, k, z); v = quad([shrink(N.inner(psi, psi, 0)), shrink(N.inner(psi, c, 0))], 2*al); e = list(quad.err); w = quad([shrink(N.inner(c, c, 1))], 2*al); return dict(zip(('N', 'pc', 'cc'), map(ball, v+w)), R=str(R), quad=['%.0e' % x for x in e+quad.err], mem=round(N.mem()))
if __name__ == '__main__':
    A = sys.argv[1:]; io = A[0] == '-ion'; d = json.load(open(A[1] if io else A[0])); F = N.family(d); bad = 0
    if io: L = [(lambda R: ion(F, d, N.fr(A[2]), N.fr(A[3]), N.fr(A[4]), R))]; pts, out = A[5], A[6]
    else: Q = json.load(open(A[1]))[A[0].split('fam')[-1][:2]]; L = [(lambda R: node(F, d, Q, R))]; pts, out = A[2], A[3]
    with open(out, 'w') as g:
        for w in pts.split(','):
            o = L[0](Fraction(w)); g.write(json.dumps(o)+'\n'); g.flush(); n0 = float(o['N'][0]); rel = max(o[k][1]/(abs(float(o[k][0]))*1e8 if k in ('rr', 'zz') else n0) for k in ('N', 'tT', 'tH', 'uH', 'pu', 'uu', 'rr', 'zz', 'pc', 'cc') if k in o); bad = max(bad, rel); print('R', w, {k: ('%.6e' % float(v[0]), '%.0e' % v[1]) for k, v in o.items() if k in ('N', 'tH', 'rr', 'zz', 'pc', 'cc')}, o['quad'], o.get('info'), o.get('time'), o['mem'], flush=True)
    print('RESULT enclosures B %s: %d points, largest radius / N (rr, zz: 1e-8 radius/value) %.0e, mem %.0f %s' % (os.path.basename(A[1] if io else A[0]), len(pts.split(',')), bad, N.mem(), 'OK' if bad < 1e-13 else 'WIDE'), flush=True)
