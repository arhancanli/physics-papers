# Middle region, program B, last step in ball arithmetic. The raw forms of engine_R.py are polynomials in tau = R - Rc of known degree (6, 6, 7, 7, 6, 6, 14, 14 ; second-level form 6): they are rebuilt EXACTLY (as balls) from their values at the
# points; points that are not needed serve as a check (the polynomial must overlap the value there). No derivative formula of program A is used. Level counts: files of levels_mid_B.py (outward rounded intervals of h2_levels_B / h2p_B).
# usage: mid_R.py plan FAMDIR qs.json   |   mid_R.py run FAMDIR NODEDIR LEVELDIR qs.json 10 09 .. 01    (environment TOP: start of the first family beyond its right end)
import sys, os, json, math, glob, bisect; H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
from fractions import Fraction as Fr
XT = '1.3e-6'                                                                   # tail theorem: -1 - E(R) <= XT for R >= 14
def nodes(a, b, n): a, b = Fr(repr(a)), Fr(repr(b)); return [((a+b)/2-(b-a)/2*Fr(round(math.cos(math.pi*i/(n-1))*10**6), 10**6)) for i in range(n)]
def plan(famdir, ids=None):
    from levels_mid_B import zline
    out = {}
    for n in ids or ['%02d' % i for i in range(1, 11)]: d = json.load(open('%s/fam%s.json' % (famdir, n))); z = zline(d['a'], d['b']); out[n] = {'R': [str(x) for x in nodes(d['a'], d['b'], 17)], 'ion': [str(x) for x in nodes(d['a'], d['b'], 8)], 'z': ['%.5f' % z[0], '%.5f' % z[1], repr(d['a'])]}
    return out
def run(famdir, nodedir, levdir, qsfile, ids):
    from flint import arb, arb_poly, fmpq, ctx
    ctx.prec = 400; T = arb_poly([0, 1]); QS = json.load(open(qsfile)); PL = plan(famdir, ids); fr = lambda v: arb(Fr(v).numerator)/Fr(v).denominator; bl = lambda v: fr(v[0])+arb(0, v[1]); up = lambda v: arb(max(float(v.upper()), 0.)*(1+1e-14)+1e-300)
    neg, pmin = [], []; allok = True; prev = None; end = None; top0 = None
    def Elow(Rm): lo = float(Rm.lower()); n = bisect.bisect_right(neg, -lo); t = -1-arb(XT); return arb(min(float(t.lower()), pmin[n-1])) if n else t
    class Lag:
        """polynomial through (t_j, y_j), y_j balls, kept as sum_j y_j l_j: the Lagrange basis l_j (exact points) is evaluated first, the balls come last, so a radius is multiplied by sum |l_j| only.
        (Multiplying out would give coefficients with independent radii: loss of about 10^7 for degree 14; found by an independent check before the first run.)"""
        def __init__(s, t, y):
            s.y = y; s.L = []
            for i, a in enumerate(t):
                l = arb_poly([1])
                for j, b in enumerate(t):
                    if j != i: l = l*arb_poly([-b, 1])*(1/(a-b))
                s.L.append(l)
        def __call__(s, x):
            if isinstance(x, arb): return sum((y*l(x) for y, l in zip(s.y, s.L)), arb(0))
            return sum((l(x)*y for y, l in zip(s.y, s.L)), arb_poly([0]))
        def poly(s): return sum((l*y for y, l in zip(s.y, s.L)), arb_poly([0]))
    for n in ids:
        d = json.load(open('%s/fam%s.json' % (famdir, n))); a, b = d['a'], d['b']; assert end is None or b == end; end = a; Rc = fr(repr(d['Rc'])); V = {}; W = {}
        for f in glob.glob('%s/rB%s_*.jsonl' % (nodedir, n)):
            for l in open(f): v = json.loads(l); V[Fr(v['R'])] = v
        for f in glob.glob('%s/jB%s*.jsonl' % (nodedir, n)):
            for l in open(f): v = json.loads(l); W[Fr(v['R'])] = v
        xs = sorted(V); ys = sorted(W); assert len(xs) >= 15 and len(ys) >= 7, 'points missing'; chk = 0
        def poly(P, D, deg):
            """polynomial of degree deg through deg+1 of the points; the other points must agree"""
            nonlocal chk
            X = sorted(P); m = len(X); I = sorted({round(i*(m-1)/deg) for i in range(deg+1)}); assert len(I) == deg+1; tau = lambda x: arb(x.numerator)/x.denominator-Rc; p = Lag([tau(X[i]) for i in I], [D(P[X[i]], X[i]) for i in I])
            for i in range(m):
                if i not in I: assert p(tau(X[i])).overlaps(D(P[X[i]], X[i])), 'check point'; chk += 1
            return p
        g = {k: poly(V, lambda v, x, k=k: bl(v[k]), m) for k, m in (('N', 6), ('tT', 6), ('tH', 7), ('uH', 7), ('pu', 6), ('uu', 6), ('rr', 14), ('zz', 14))}; g = {k: (v if k in ('rr', 'zz') else v.poly()) for k, v in g.items()}; ion = poly(W, lambda v, x: bl(v['cc'])-(arb(x.numerator)/x.denominator)/2*bl(v['pc']), 6)
        R_ = T+Rc; k_ = R_*arb('0.5'); q_ = arb_poly([fr(c) for c in QS[n]['q']]); s_ = arb_poly([fr(c) for c in QS[n]['s']]); z_ = arb_poly([fr(PL[n]['z'][0])-fr(PL[n]['z'][1])*fr(PL[n]['z'][2]), fr(PL[n]['z'][1])])(R_)
        den = k_*k_*g['N']; Pm = (g['tT']+g['tH']+g['uH']*2)*g['N']-g['tH']*g['pu']*2; Pgap = z_*den-g['tH']; Pdq = g['tH']-q_*den; Ps = s_*den*2+g['tH']; lv = sorted((json.loads(l) for l in open('%s/lev%s.jsonl' % (levdir, n))), key=lambda v: -v['Rb']); assert all(v['ok'] for v in lv) and lv[0]['Rb'] >= b-1e-9 and lv[-1]['Ra'] <= a+1e-9 and all(abs(u['Ra']-v['Rb']) < 1e-12 for u, v in zip(lv, lv[1:]))
        z0, z1, a0 = (Fr(v) for v in PL[n]['z']); wl = lambda R: R*(z0+z1*(R-a0))-1                      # R (z(R) - 1/R) for the line z of this family, exact
        for v in lv:                                                                     # the counts must belong to this line: lam Rb >= R (z(R) - 1/R) on the whole cell, enlarged by 1e-12 to the left (a parabola: both ends and the vertex), and 2 e1 <= lam < e1
            ra, rb, la, e = (Fr(v[k]) for k in ('Ra', 'Rb', 'lam', 'e1')); ra -= Fr(1, 10**12); m = [wl(ra), wl(rb)]+([wl((a0*z1-z0)/(2*z1))] if z1 and ra < (a0*z1-z0)/(2*z1) < rb else []); assert la*rb >= max(m) and 2*e <= la < e, 'level cell does not belong to the line z'
        top = b
        if prev is None: top = top0 = float(os.environ.get('TOP', b)); assert lv[0]['Rb'] >= top0-1e-9                      # the family may be used beyond its right end: all forms are polynomials, the level cells must reach that far
        # Joints: the level cells of a family end at a + 1e-14 (rounding of the grid); the last one is extended to a, which the enlarged test above covers (the count at Rb and E_0 hold for every R <= Rb).
        assert abs(lv[-1]['Ra']-a) < 1e-13; cells = [(a if v is lv[-1] else v['Ra'], min(v['Rb'], top), v['Rb'], v['e1']) for v in lv if v['Ra'] < top]
        # No hole: consecutive cells share the same floating-point number, the first one begins at top, the last one ends at a = right end of the next family (asserted above: b == end). Below every ball has to contain both ends of its cell.
        assert cells[0][1] == top and cells[-1][0] == a and all(p[0] == q[1] for p, q in zip(cells, cells[1:])) and all(p[0] < p[1] <= p[2] for p in cells), 'hole between cells'; seen = []
        worst = 9e9; cnt = 0; ok = True
        for Ra, Rb, Rr, e1 in cells:
            st = [(Ra, Rb)]
            while st and ok:
                u, v = st.pop(); h = arb(v-u)/2*arb('1.000000001')+arb('1e-13'); c = arb((u+v)/2)-Rc; sh = arb_poly([c, 1]); dl_ = arb(0, h); E = lambda p: p(sh)(dl_); R = Rc+c+dl_; assert R.contains(arb(u)) and R.contains(arb(v)), 'ball smaller than the cell'; k = R/2; N = E(g['N']); D = k*k*N
                E0 = 1/R+2*arb(Rr)*arb(e1)/R
                good = False; s = None
                if N > 0 and E(ion) < 0:
                    gap = E(Pgap)/D; hq = E(q_)+E(Pdq)/D
                    if gap > 0:
                        gl = arb(gap.lower()); G = up(1+(hq-E0)/gl); k3 = k*k*k*N; er, ez = up(E(g['rr'])/k3), up(E(g['zz'])/k3); uu, pu, dl = up(E(g['uu'])/N), up(abs(E(g['pu'])/N)), up(abs(E(Pdq)/D)); S = up((G*er).sqrt()); y = arb(0); fine = True            # y = sqrt(x): y (1-(dl+y^2)/gap) <= S
                        for _ in range(300):
                            w = 1-(dl+y*y)/gl
                            if not w > arb('0.3'): fine = False; break
                            y = up(S/w)
                        y = up(y*arb('1.0000001')); fine = fine and bool(y*(1-(dl+y*y)/gl) > S)
                        if fine:
                            x = up(y*y); lo, hi = ((gl-dl)/3).sqrt(), gl.sqrt(); fine = bool(y < lo)
                            for _ in range(70):
                                m = arb(((lo+hi)/2).mid()); lo, hi = (m, hi) if m*(1-(dl+m*m)/gl) > S else (lo, m)
                            x2 = arb((lo*lo).lower()); sq = E(Ps)/D; best = None
                            for i in range(1, 11): mu = arb(i)/20; Kc = up((hq-Elow(R/mu)/mu)/(1-mu)-sq+x); cc = up(mu/(1-mu)+Kc/gl); best = cc if best is None or float(cc) < float(best) else best
                            e1_ = 2*y*((G*ez).sqrt()+(dl+x)*(uu/gl).sqrt())+2*x*pu; e2_ = 2*y*((G*ez).sqrt()+pu*S+(dl+x)*(uu.sqrt()+pu)/gl.sqrt()); er_ = up(e1_ if float(e1_.upper()) < float(e2_.upper()) else e2_)+best*x; main = -E(Pm)/(D*N); low = main-er_; good = fine and bool(low > 0); s = (hq, x, x2, main, low, gl, G, er, ez)
                if not good:
                    if v-u < 2e-6: ok = False; print('  FAIL at R = %.6f' % ((u+v)/2), None if s is None else [float(w.mid()) for w in s], 'second-level form', E(ion).str(4)); break
                    m = (u+v)/2; st += [(u, m), (m, v)]; continue
                hq, x, x2, main, low = s[:5]
                if prev is None: ok &= bool(arb(XT)+hq+1 < x2)
                elif prev[0] != n: ok &= bool(prev[1]+hq-prev[2] < x2)
                else: ok &= bool(prev[1] < x2)                                                       # neighbouring cells: x at the common end is below the second root
                prev = (n, x, hq); neg.append(-v); seen.append((u, v, R)); lw = float((hq-x).lower())-1e-14; pmin.append(min(lw, pmin[-1]) if pmin else lw); worst = min(worst, float((low/main).lower())); cnt += 1; last = s
            if not ok: break
        allok &= ok
        if not ok: print('family', n, 'FAIL'); break
        # the accepted cells (after halving) run without a hole from top to a, and the outer balls contain the decimal numbers themselves (2.7 and 14.05 are not floating-point numbers)
        assert seen[0][1] == top and seen[-1][0] == a and all(p[0] == q[1] for p, q in zip(seen, seen[1:])) and seen[-1][2].contains(fr(repr(a))) and seen[0][2].contains(fr(repr(top))), 'hole between accepted cells'
        print("family %s [%g, %g]: %d cells, %d check values agree, smallest (lower bound)/(main term) %.3f ; at the left end E in [%.9f, %.9f], gap %.3f Gamma %.2f eps %.1e eps' %.1e main %.3e OK" % (n, a, b, cnt, chk, worst, float((last[0]-last[1]).lower()), float(last[0].upper()), *(float(w.mid()) for w in last[5:]), float(last[3].mid())), flush=True)
    b0 = float(top0); print("RESULT middle B, enclosure: E'(R) > 0 on [%s, %s] : %s" % (end, top0, 'FAIL' if not allok else 'OK' if b0 >= 14 else 'TEST ONLY (does not start at R = 14)'))
if __name__ == '__main__':
    if sys.argv[1] == 'plan': print(json.dumps(plan(sys.argv[2]), indent=1))
    else: run(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], sys.argv[6:])
