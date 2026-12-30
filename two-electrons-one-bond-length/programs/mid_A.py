# Middle region, program A, last step: from the certified matrices (engine_M) to E'(R) > 0 on [a, b] for all families, from right (R = 14, tail theorem) to left (R = 2.7). Ball arithmetic; polynomials in tau = R - Rc.
# usage: mid_A.py FAMDIR MATDIR  i j k ...   (families in decreasing order of R)
import sys, os, json, math, bisect; H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import numpy as np
from flint import arb, arb_poly, arb_series, ctx
import h2_levels_A as LV
from h2p_grid_A import fsolve, enclose
ctx.prec = 200; ctx.cap = 4; OPS = 'KVP'; XT = 1.3e-6; Ta = arb_poly([0, 1])                   # tail theorem: -1 - E(R) <= XT for R >= 14
def third(Rb, lam):
    """at most two levels of h1 + h2 (sector S) below lam at R = Rb: every m = 0 level except the lowest even and the lowest odd is >= lam - e1, every m != 0 level >= lam/2. Returns (ok, lower bound e1)"""
    R = arb(Rb); q0, N0, _ = fsolve([Rb]); en = enclose(Rb, float(q0[0]), float(N0[0])); e1 = -2*en[1]/R**2; e1 = arb(e1.lower()); d = arb(lam)-e1
    if not (d < 0 and arb(lam) < e1 and arb(lam) >= 2*e1): return False, e1            # lam < e1: essential spectrum; lam >= 2 e1: two partners, each >= lam - e1, have a sum >= 2(lam - e1) >= lam
    qg = float((-R*R*d/2).lower())*(1-1e-12); Mg, Ng = LV.fl(Rb, qg); ev, od = Ng(0, 0), Ng(1, 0); qu = float((-R*R*arb(lam)/4).lower())*(1-1e-12); Mf, Nf = LV.fl(Rb, qu)
    r = [LV.pair_below(Rb, qg, 1, 0, 0, 0, Mg, ev), LV.pair_below(Rb, qg, 0, 1, 0, 0, Mg, ev), LV.pair_below(Rb, qg, 1, 0, 1, 0, Mg, od), LV.pair_below(Rb, qg, 0, 1, 1, 0, Mg, od), LV.pair_below(Rb, qu, 0, 0, 1, 1, Mf, Nf(1, 1)), LV.pair_below(Rb, qu, 0, 0, 2, 1, Mf, Nf(2, 1))]
    return all(r), e1
def matrix(files):
    M = {}
    for f in files:
        for l in open(f):
            d = json.loads(l); v = arb(d['mid'])+arb(0, d['rad']); M[d['A'], d['i'], d['B'], d['j'], d['w']] = v; M[d['B'], d['j'], d['A'], d['i'], d['w']] = v
            if d['w'] == '1': M[d['A'], d['j'], 'P', d['i'], '1'] = v; M['P', d['i'], d['A'], d['j'], '1'] = v        # That, Vhat symmetric
    return M
def form(M, a, b, w, nf): return sum((a[A][i]*b[B][j]*M[A, i, B, j, w] for A in a for i in range(nf) for B in b for j in range(nf)), arb_poly([0]))
def at(p, c, h): return p(arb_poly([c, 1]))(arb(0, h))                             # Taylor form around the middle of the cell
class Fam:
    def __init__(s, d, M, ion, MI):
        s.d = d; nf = len(d['C']); R = arb_poly([arb(repr(d['Rc'])), 1]); k = R*arb('0.5'); t = [Ta**i for i in range(nf)]; dt = [i*Ta**(i-1) if i else arb_poly([0]) for i in range(nf)]; one = {'P': t}
        s.N = form(M, one, one, '1', nf); s.T = form(M, {'K': t}, one, '1', nf); s.V = form(M, {'V': t}, one, '1', nf); hw = (d['b']-d['a'])/2
        x = hw*np.cos(np.pi*(np.arange(13)+.5)/13); f = lambda p, y: float(p(arb(y)).mid()); qv = [f(s.T, y)/f(s.N, y)/((d['Rc']+y)/2)**2+f(s.V, y)/f(s.N, y)/((d['Rc']+y)/2) for y in x]; q = arb_poly([float(v) for v in np.polynomial.polynomial.polyfit(x, qv, 10)]); s.q = q; dq = q.derivative(); s.dq = dq
        s.r = form(M, {'K': t, 'V': [k*v for v in t], 'P': [-k*k*q*v for v in t]}, {'K': t, 'V': [k*v for v in t], 'P': [-k*k*q*v for v in t]}, 'r', nf)                 # k^4 int rho r^2
        b = {'K': [R*v-w for v, w in zip(dt, t)], 'V': [k*R*v for v in dt], 'P': [-k*k*((R*v+w)*q+w*R*dq) for v, w in zip(dt, t)]}; s.z = form(M, b, b, 'r', nf)
        u = {'P': [-R*v for v in dt]}; s.pp = form(M, one, one, 'r', nf); s.un = form(M, u, u, '1', nf); s.pu = form(M, one, u, '1', nf); s.Tu = form(M, {'K': t}, u, '1', nf); s.Vu = form(M, {'V': t}, u, '1', nf)
        g = lambda A, B, w: MI[A, 0, B, 0, w]; s.ion = g; s.di = ion
    def ion_ok(s, R, z):
        """int r12 |(H-z)psi|^2 < <psi,(H-z)psi>"""
        k = R/2; w = k*k*z; g = s.ion; A = g('K', 'K', 'r')+k*k*g('V', 'V', 'r')+w*w*g('P', 'P', 'r')+2*k*g('K', 'V', 'r')-2*w*g('K', 'P', 'r')-2*w*k*g('V', 'P', 'r'); L = g('K', 'P', '1')+k*g('V', 'P', '1')-w*g('P', 'P', '1'); v = (A/k-L)/g('P', 'P', '1'); return bool(v < 0), v
def taylor(fun, c, h):
    """range of every function in the list fun(tau) on |tau - c| <= h: Taylor polynomial of degree 2 at the middle point plus the third coefficient on the whole cell (no loss through dependence)"""
    mid = fun(arb(c)); wide = fun(arb(c)+arb(0, h)); d = arb(0, h); out = []
    for p, w in zip(mid, wide): a0, a1, a2 = p[0], p[1], p[2]; out.append(a0+d*a1+a2*arb(0).union(arb(h)*h)+w[3]*(d*d*d))
    return out
def solve(fam, c, h, z2, E0, Elow):
    """cell R in Rc + c +- h, phi normalized. x = q - E = <chi,(H-E)chi> =: D^2, <chi,phi> = |chi|^2 <= x/gam, <chi,W chi> <= Gam x.
    r_E = r + (qh-E) phi : x = <chi,r_E> <= sqrt(Gam er) sqrt(x) + (dl+x) x/gam, dl >= |qh-q|. So x <= x1 or x >= x2 (roots of sqrt(x)(1-(dl+x)/gam) = sqrt(Gam er)); continuity in R decides.
    a^2 R E' = -main + 2<chi,zeta_E> - <chi,(T-2s-E)chi> + x, zeta_E = zeta + (qh-E) u"""
    R = arb(repr(fam.d['Rc']))+c+arb(0, h); up = lambda v: arb(max(float(v.upper()), 0.)*(1+1e-14)); Rc = arb(repr(fam.d['Rc']))
    def fun(c0):
        def g(p): w = p(arb_poly([c0, 1])); return arb_series([w[i] for i in range(4)], 4)
        Rs = arb_series([c0+Rc, 1], 4); k = Rs*arb('0.5'); N = 1/g(fam.N); ik = 1/k; ik2 = ik*ik; T = g(fam.T)*N*ik2; q = T+g(fam.V)*N*ik; qh = g(fam.q); s = -qh-Rs*g(fam.dq); pu = g(fam.pu)*N; Hu = g(fam.Tu)*N*ik2+g(fam.Vu)*N*ik; k3 = N*ik2*ik
        return [q, q-qh, g(fam.r)*k3, g(fam.z)*k3, g(fam.un)*N, T+q+(Hu-q*pu)*2, pu, s*2+q]
    q, dq, er, ez, un, main0, pu, sq2 = taylor(fun, c, h)
    g = z2-q
    if not g > 0: return None
    G = up(1+(q-E0)/g); g = arb(g.lower()); er, ez = up(er), up(ez); un = up(un).sqrt(); dl = up(abs(dq)); S = (G*er).sqrt(); x = arb(0)
    for _ in range(200):
        den = 1-(dl+x)/g
        if not den > 0: return None
        x = up((S/den)**2)
    x = x*arb('1.0000001'); lhs = lambda y: y.sqrt()*(1-(dl+y)/g)
    if not lhs(x) > S: return None
    x2 = x                                                                         # largest y with lhs > S on [x, y]: lhs increases up to (g-dl)/3, then decreases
    top = (g-dl)/3
    if not x < top: return None
    lo, hi = top, g
    for _ in range(60):
        m = arb(((lo+hi)/2).mid())
        if lhs(m) > S: lo = m
        else: hi = m
    x2 = arb(lo.lower()); dE = dl+x
    main = main0; best = None
    for i in range(1, 11):
        mu = arb(i)/20; K = up((q-Elow(R/mu)/mu)/(1-mu)-(sq2-x)); cc = mu/(1-mu)+K/g; best = cc if best is None or float(cc.upper()) < float(best.upper()) else best
    ap = up(abs(pu)); err = 2*x.sqrt()*((G*ez).sqrt()+dE*un/g.sqrt())+best*x+2*x*ap; alt = 2*x.sqrt()*((G*ez).sqrt()+ap*(G*er).sqrt()+dE*(un+ap)/g.sqrt())+best*x; err = alt if float(alt.upper()) < float(err.upper()) else err      # alt: u replaced by u - <phi,u> phi
    low = -main-err; return {'R': R, 'q': q, 'x': x, 'x2': x2, 'G': G, 'g': g, 'main': -main, 'err': err, 'low': low, 'eps': er, 'epz': ez}
def out9(lo, hi): return '[%.9f, %.9f]' % (math.floor(lo*1e9)/1e9, math.ceil(hi*1e9)/1e9)              # outward
def joint(F, R, xs, p3, Elow):
    lam = round(float(np.interp(R, xs, p3)), 4)-.003; good, e1 = third(R, lam); good = good and F.ion_ok(arb(R), 1/arb(R)+lam)[0]; s = solve(F, R-F.d['Rc'], 1e-9, 1/arb(R)+lam, 1/arb(R)+2*e1, Elow); return (float((s['q']-s['x']).lower()), float(s['q'].upper())) if good and s else (float('nan'),)*2
def run(famdir, matdir, ids, h0=.02, lev=.02):
    neg, pmin = [], []                                                                      # (R right end, lower bound of E) of finished cells, decreasing R
    def Elow(Rm):
        lo = float(Rm.lower()); n = bisect.bisect_right(neg, -lo)                    # finished cells with right end >= lo; pmin = running minimum (the cells come with decreasing R)
        return arb(min(-1-XT, pmin[n-1]) if n else -1-XT)
    allok = True; prev = None; end = None
    for n in ids:
        d = json.load(open('%s/fam%s.json' % (famdir, n))); ion = json.load(open('%s/ion%s.json' % (famdir, n))); ls = lambda s: sorted(os.path.join(matdir, f) for f in os.listdir(matdir) if f.startswith(s)); F = Fam(d, matrix(ls('fam%s_' % n)), ion, matrix(ls('ion%s_' % n)))
        assert end is None or d['b'] == end, 'families must touch'; end = d['a']; Rb = d['b'] if prev is not None else float(os.environ.get('TOP', d['b'])); worst = 1e9; ncell = 0; ok = True
        FL = json.load(open(os.path.join(H, 'data', 'levels_float.json'))) if os.path.exists(os.path.join(H, 'data', 'levels_float.json')) else None; xs = [v['R'] for v in FL]; p3 = [v['pairs'][2]-1/v['R'] for v in FL]
        lowE = 0.; last = None; where = None; lowabs = 9e9
        while Rb > d['a']+1e-12 and ok:
            Ra = max(Rb-lev, d['a']); lam = round(float(np.interp(Rb, xs, p3)), 4)-.003; good, e1 = third(Rb, lam)
            if not good: print('levels undecided at', Rb, lam); ok = False; break
            st = [(Ra, Rb)]
            while st:
                u, v = st.pop(); hc = (v-u)/2; c = (u+v)/2-d['Rc']; R = arb(repr(d['Rc']))+c+arb(0, hc*(1+1e-9)); z2 = 1/R+arb(Rb)*lam/R; E0 = 1/R+2*arb(Rb)*e1/R; io, val = F.ion_ok(R, z2); s = solve(F, c, hc*(1+1e-9), z2, E0, Elow) if io else None
                if s is None or not s['low'] > 0:
                    if hc < 1e-4: print('  FAIL at R = %.5f' % float(R.mid()), 'ion', val, s and {k: float(w.mid()) for k, w in s.items()}); ok = False; break
                    m = (u+v)/2; st += [(u, m), (m, v)]; continue                    # right part first
                x = float(s['x'].upper()); lowE = float((s['q']-s['x']).lower())-1e-14
                if prev is not None and prev[0] == n and not prev[1] < s['x2']: print('  neighbour FAIL'); ok = False      # at the common end x <= x1 of the cell before; so x < x2 here, hence x <= x1 here
                if prev is not None and prev[0] != n:                                  # change of the family at the common end: x_new(R) = x_old(R) + q_new - q_old must stay below the second root
                    if not prev[1]+(s['q']-prev[2]) < s['x2']: print('  joint FAIL'); ok = False
                if prev is None and not arb(XT)+(s['q']+1) < s['x2']: print('  start FAIL'); ok = False      # at R = 14: E >= -1 - XT
                prev = (n, s['x'], s['q']); neg.append(-v); pmin.append(min(lowE, pmin[-1]) if pmin else lowE); rel = float((s['low']/s['main']).lower()); where = v if rel < worst else where; worst = min(worst, rel); lowabs = min(lowabs, float((s['low']/R).lower())); ncell += 1; last = s
            Rb = Ra
        if last is not None and ok and d['a'] <= 2.71875 <= d['b']:                # overlap with the first claim: its bounds at R = 87/32 are L = -1.077110561, U = -1.076472944
            print('  overlap at R = 2.71875: E in %s; first claim: [-1.077112561, -1.076472944]' % out9(*joint(F, 2.71875, xs, p3, Elow)))
        if prev is not None and d['b'] == 14.0 and ok: print('  overlap at R = 14: E in %s; tail claim: [-1.0000013, -1)' % out9(*joint(F, 14.0, xs, p3, Elow)))
        allok &= ok
        if last is None: print('family', n, 'FAIL'); break
        f = lambda k: float(last[k].mid()); print('family %s [%g, %g]: %d cells, a^2 R E\' > 0, smallest (lower bound)/(main term) %.3f near R = %.3f, a^2 E\' >= %.3e ; at the left end: E in [%.6f, %.6f], gap %.3f Gamma %.2f eps %.1e eps\' %.1e R E\' main %.4e error %.2e %s' % (n, d['a'], d['b'], ncell, worst, where, lowabs, lowE, float(last['q'].upper()), f('g'), f('G'), f('eps'), f('epz'), f('main'), f('err'), 'OK' if ok else 'FAIL'), flush=True)
        if not ok: break
    print("RESULT middle A: E'(R) > 0 on [%s, %s] : %s" % (end, os.environ.get('TOP', json.load(open('%s/fam%s.json' % (famdir, ids[0])))['b']), 'FAIL' if not allok else 'OK' if float(os.environ.get('TOP', json.load(open('%s/fam%s.json' % (famdir, ids[0])))['b'])) >= 14 else 'TEST ONLY (does not start at R = 14: start of the continuity argument and the bounds of E(R/mu) are not justified)'))
if __name__ == '__main__': run(sys.argv[1], sys.argv[2], sys.argv[3:])
