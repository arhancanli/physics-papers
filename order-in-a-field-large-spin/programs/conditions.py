# conditions.py: the numerical conditions of Proposition 6.3 of the paper (F_T(B) < B_T for all blocks, start, far scales, source), in ball arithmetic
# (python-flint, 80 bits, outward rounding). The tables B are read from tables.txt; where they come from does not matter, they are only checked here.
# usage: python3 -I conditions.py            the nine rows of the table in Proposition 6.3 (about fifteen seconds)
#        python3 -I conditions.py control    one step below the threshold: must be refused
#        python3 -I conditions.py chain      all sizes between the thresholds and the range of Section 8, in intervals without holes (about three minutes)
#        python3 -I conditions.py tables     computes tables.txt again (floating choice of a fixed point, times 1.01)
# case R: pairs with hops of range 2n-1 or 2n, cells of n^3 sites, size = n.   case S: M = 2S orbitals per site, size = M.
import sys, os, math
from flint import arb, ctx
ctx.prec = 80
HERE = os.path.dirname(os.path.abspath(__file__)); LN2 = arb(2).log()
def dec(x): return arb(x)                       # a decimal string becomes a ball that contains the number
def P2(e): return (arb(e)*LN2).exp()
def two(k): return arb(2)**k
def lg(x): return float((x.log()/LN2).mid()) if x > 0 else -1e9      # floating logarithm, used only to choose regimes
def up(x): return float(x.mid())+float(x.rad())*1.0000001+1e-300
# certified by geometry.py: r_T <= these numbers, and the weight 17
R_R = ['0.077156', '0.071792', '0.068009', '0.063154', '0.059011', '0.054370', '0.050510', '0.046976']
R_S = ['0.290349', '0.265355', '0.250389', '0.238740', '0.234729', '0.231135', '0.227639', '0.217162', '0.207738', '0.199261']
KM = 600          # scales up to KM are summed one by one
J1 = 300          # blocks with longest side above 2^J1 and scales above KM are covered by Lemma 6.2
PAR = {'R': dict(g0='0.15', g1='0.1', gs='0.1', c='3', lz='0.02'), 'S': dict(g0='0.15', g1=None, gs='0.07', c='0.5', lz='0.025')}
SIZE_OF_TABLE = {'R': 64, 'S': 61}

class Case:
    def __init__(s, geo, lo, hi, zs):
        """all bounds are one-sided for every size in [lo, hi]"""
        p = PAR[geo]; s.R = geo == 'R'; s.zs = dec(zs); s.g0, s.gs, s.c, s.lz = (dec(p[x]) for x in ('g0', 'gs', 'c', 'lz')); s.g1 = dec(p['g1']) if s.R else None
        s.NT = SIZE_OF_TABLE[geo]
        if s.R:
            s.M = arb(lo)**3; s.Mu = arb(hi)**3; s.n = lo; s.zlo = arb(4*lo-1)**3-1; s.zu = arb(4*hi+1)**3-1; s.zM = (arb(4*lo+1)**3-1)/s.M; s.rT = [dec(x) for x in R_R]; s.ks = 6; s.Nb = 26
        else:
            s.M = arb(lo); s.Mu = arb(hi); s.zM = arb(6); s.zu = 6*s.Mu; s.rT = [dec(x) for x in R_S]; s.ks = 7; s.Nb = 6
        s.D = 2*(2+s.lz)*s.zu
    # ---- geometry of the blocks
    def sides(s, i): return ((1, 1, 1) if i == 0 else (i, i+1, i+1)) if s.R else (1+(i+2)//3, 1+(i+1)//3, 1+i//3)
    def vol(s, i): a, b, c = s.sides(i); return a*b*c
    def h(s, i): return i if s.R else sum(s.sides(i))-2
    def h1(s, i): return i if s.R else max(2, s.h(i)-1)
    def first(s): return 2 if s.R else 1                       # smallest regime with hops
    def W(s, i): a, b, c = s.sides(i); return 12*(3*i+2)**3 if s.R else 3*(a+1)*(b+1)*(c+1)
    def BT(s, i): return s.B[i] if i < s.NT else s.c*(arb(i).log()*dec('1.75')).exp()
    def sigma(s, i):                                           # 1 + (mean number of partners inside T)/z
        if not s.R: return 1+sum(arb(2*(x-1))/x for x in s.sides(i))/6
        p = arb(1); r = 2*s.n
        for x in s.sides(i): L = x*s.n; p *= arb(L) if L <= r+1 else 2*r+1-arb(r*(r+1))/L
        return 1+p/s.zlo
    # ---- consequences of the hypothesis
    def set_table(s, B):
        s.B = B; s.tt = (min((12*B[3], dec('5.6')*B[4]), key=lambda x: float(x.mid()))/s.zlo) if s.R else B[0]/s.M
        s.d = (dec('1.5')*s.tt).sqrt(); s.m2 = 1-(s.zs+s.d)**2-3*s.tt
        if not s.m2 > dec('0.001'): raise ValueError('no order parameter')
        s.m = s.m2.sqrt(); eps = s.d+s.lz*s.zs/(1-s.zs**2).sqrt()
        s.a = (arb(1)/4+(B[0]/2+1)/(s.M*s.m2)).sqrt(); s.base = 2*eps*(s.zs+s.d)+4*s.tt+2*s.lz; s.memo = {}; s.flo = {}; s.cap = s.NT; s.farcheck = s.far(); s.cap = s.farcheck[3]; s.srcs = {}
    def X(s, i, g): return (1-2*g)**2*s.m2*s.M*s.vol(i)/(4*arb(2).sqrt()*(1+s.BT(i)))
    # ---- one regime at one scale: (alpha, weight of the bad configurations)
    def failure(s, i, v, ke, Nc):                              # exchanges, both weights: formula (5.15)
        h, h1, q = s.h(i), s.h1(i), (s.gs*s.m)**-2; p = 32*s.D**2*arb(ke)**4/arb(4)**ke
        return (1+v**(2*h1)*q)*Nc*(2*h+1)**3*s.Mu**(h+1)*h**3*4*q*v**(2*(h-1))*p + s.Mu*s.vol(i)*h1**3*q*v**(2*(h1-1))*p
    def regime(s, i, k):
        if (i, k) in s.memo: return s.memo[i, k]
        bet = arb(7)/96*(1+2/arb(4)**k)/two(k); Nc = (two(k+1)+4*max(s.sides(i))+4)**3; v = None
        if i == 0: al = bet.sqrt()/s.g0*((arb(1)/3+4/(9*two(k))) if s.R else 1); bad = 2*Nc*(-s.X(0, s.g0)).exp()
        elif s.R and i == 1: al = (17*bet).sqrt()/s.g1; bad = 6*Nc*(-s.X(1, s.g1)).exp()
        else:
            h = s.h(i); ke = 2*k+40
            while True:
                v = 8*s.D*ke*ke; ex = s.failure(i, v, ke, Nc); e = lg(ex)+4*k+77
                if e < 0: break
                ke += max(1, int(e/2))
            ins = (-s.X(i, s.gs)).exp(); al = (s.W(i)*4*h**3*v**(h-1)*bet).sqrt()/s.gs; bad = (6 if s.R else 2)*Nc*ins+ins+ex
        s.memo[i, k] = (al, bad, v); s.flo[i, k] = (lg(al), lg(bad)); return s.memo[i, k]
    # ---- the sum over the scales k >= ks for a block of volume T; p = 1.01 (z e_T/M)^(1/2)
    def tail(s, ks, i, T, p):
        sq = arb(T).sqrt(); c1 = lg(p*s.a*sq); c2 = lg(202*s.Mu*T); A = arb(0); Q = arb(0); change = arb(0); hop = i >= s.first(); at = ks if hop else None
        for k in range(ks, KM+1):
            best = None
            for q in range(i, max(i, min(i+2, s.cap))+1):      # never above the regime that Lemma 6.2 uses beyond KM
                s.regime(q, k); x, y = s.flo[q, k]; c = max(c1+x, c2+y)
                if best is None or c < best[0]: best = (c, q)
            i = best[1]; al, bad, v = s.memo[i, k]; A += al; Q += bad; s.srcs[i] = min(k, s.srcs.get(i, k))
            if i >= s.first() and not hop: hop = True; at = k; change = arb(4)/s.gs*two(-k)/two(k).sqrt()      # from U to U'
        far = 7*P2(-dec('0.065')*KM)
        return p*s.a*sq*(A+change+far)+202*s.Mu*T*(Q+two(-KM)), at
    def FT(s, i, j, T, e):                                     # the best of the starts (S1) to (S4); the block lies in a cube of side 2^j
        p = dec('1.01')*(s.zM*e).sqrt(); sq = arb(T).sqrt(); out = []; jj = max(j, 1); ev = lambda q, k: 202*s.Mu*T*s.regime(q, k)[1]
        if i is not None and i < len(s.rT): t, f = s.tail(s.ks, 0, T, p); out.append((p*(1/(2*s.Nb*s.g0).sqrt()+sq*s.a*s.rT[i]/s.g0)+ev(0, s.ks)+t, 'S1', f))
        if j <= 60: t, f = s.tail(jj, 0, T, p); out.append((p*s.a*two(jj)/(arb(8).sqrt()*s.g0)+ev(0, jj)+t, 'S2', f))
        if s.R and j <= 130: t, f = s.tail(jj, 1, T, p); out.append((p*(1/(2*s.g1).sqrt()+s.a*two(jj)*(arb(17)/8).sqrt()/s.g1)+ev(1, jj)+t, 'S3', f))
        if j >= 40:
            for r in range(s.first(), min(16, s.cap)+1):
                h, h1 = s.h(r), s.h1(r); v = s.regime(r, j)[2]
                q = p*((4*v**(2*h1-1)*h1**4*(2*h1+1)**3).sqrt()/(s.gs*s.m)+s.a*two(j)*(s.W(r)*4*h**3*v**(h-1)/8).sqrt()/s.gs)+ev(r, j)
                if out and not float((q/out[0][0]).mid()) < 1: continue
                t, f = s.tail(j, r, T, p); out.append((q+t, 'S4', f))
        return min(out, key=lambda x: lg(x[0]))
    def level(s, i):
        j = 0
        while 2**j < max(s.sides(i)): j += 1
        return j
    def small(s): return [s.FT(i, s.level(i), s.vol(i), s.sigma(i)+s.base) for i in range(s.NT)]
    # ---- hypotheses (6.4), (6.5) of Lemma 6.2 on ranges (k0, k1] of scales with one regime and one number ke each
    def far(s):
        i = s.first(); k0 = J1-1; worst = 0.0; last = None; cap = None
        for step in range(400):
            k1 = max(k0+1, int(k0*(1.01 if k0 < 1500 else 1.25)))
            if k0 < KM < k1: k1 = KM
            need = (5*k1+100)*LN2
            while not s.X(i, s.gs) >= need: i = i+1 if i < 200 else int(i*1.01)+1
            h, h1 = s.h(i), s.h1(i); ke = 2*k1+40
            while True:
                v = 8*s.D*arb(ke)**2
                lex = ((two(k1+1)+4*max(s.sides(i))+4)**3).log()+(h+1)*s.Mu.log()+arb(4*(2*h+1)**3*h**3*32).log()+2*s.D.log()+4*arb(ke).log()+(2*(h-1)+2*h1)*v.log()-4*(s.gs*s.m).log()+arb(4).log()-2*ke*LN2
                if lex < -(4*k1+77)*LN2: break
                ke = int(ke*1.02)+1
            if i > k0: return False, 1.0, (1.0, 1.0, i), s.first()
            cost = ((s.W(i)*4*arb(h)**3).log()+(h-1)*v.log()-2*s.gs.log())/LN2/(k0+1)
            worst = max(worst, up(cost)); last = (up(cost), up(h*v.log()/LN2/k0), i)
            if k0 == KM: cap = min(i, s.NT)
            k0 = k1
            if k0 > 10**15 and i > 200: break
        return worst < 0.87 and k0 > 10**15 and i > 200 and last[0] < 0.1 and last[1] < 0.1, worst, last, cap

def certify(c, B, name):
    c.set_table(B); o = c.small(); n = c.NT
    fb = [o[i][0]/B[i] for i in range(n)]; w = max(up(x) for x in fb); ok = all(bool(x < 1) for x in fb)
    e = [c.sigma(i)+c.base for i in range(n)]; st = max(up((e[i]/(2*c.lz)).sqrt()/B[i]) for i in range(n)); st = max(st, up(((2+c.base)/(2*c.lz)).sqrt()/c.BT(n)))      # start at lambda_0
    big = (0.0, 0)
    for j in range(7 if c.R else 5, J1+1):                     # blocks beyond the table: longest side in (2^(j-1), 2^j], volume <= 2^(3j)
        i0 = max(n, 2**(j-1) if c.R else 3*2**(j-1)-2); x = up(c.FT(None, j, 2**(3*j), 2+c.base)[0]/c.BT(i0)); big = max(big, (x, j))
    # source, formula (6.3), tori with 2^K >= 10^6 M: every regime r that was used, at the first scale k where it was used
    gam = lambda r: c.g0 if r == 0 else c.g1 if c.R and r == 1 else c.gs; ten = P2(-dec('4.5')*arb(10).log()/LN2)
    S = max(((2*c.vol(r)/gam(r)).sqrt()*min(ten, (dec('0.75')*(c.Mu.log()/LN2-k)*LN2).exp(), key=lambda x: float(x.mid())) for r, k in c.srcs.items()), key=lambda x: float(x.mid()))
    src = max([up(dec('1.01')*(c.zM*e[i]).sqrt()*arb(c.vol(i)).sqrt()*c.a*S/B[i]) for i in range(n)]+[up(dec('1.01')*(c.zM*(2+c.base)).sqrt()*dec('0.16')*c.a*S)])
    f, cost, last, cap = c.farcheck; hop = min(x[2] for x in o if x[2]) if any(x[2] for x in o) else KM
    ok = ok and w+src < 1 and st < 1 and big[0]+src < 1 and f and up(c.a) < 0.75 and float(c.m.lower()) > 0.25 and up(c.Mu.log()/LN2) < 60 and up(dec('1.01')*(c.zM*(2+c.base)).sqrt()) < 13
    dn = lambda x, q: math.floor(x*10**q)/10**q; ce = lambda x, q: math.ceil(x*10**q)/10**q      # printed bounds are rounded to the safe side
    print('%s: m^2 >= %.4f  3t <= %.3e  d <= %.4f  F_T/B_T <= %.5f  large blocks <= %.3f (j = %d)  start <= %.4f  source <= %.1e  far cost <= %.3f  B_0 = %.4f  exchanges from k = %d  %s'
          % (name, dn(float(c.m2.lower()), 4), ce(up(3*c.tt), 6 if up(3*c.tt) > 1e-4 else 8), ce(up(c.d), 4), ce(w, 5), ce(big[0], 3), big[1], ce(st, 4), ce(src, 5), ce(cost, 3), float(B[0].mid()), hop, 'HOLDS' if ok else 'REFUSED'), flush=True)
    return ok

def fixed_point(c, B, n=30, tol=1e-3):
    for it in range(n):
        c.set_table(B); N = [arb(float(x[0].mid())) for x in c.small()]
        if lg(N[0]) > 6: raise ValueError('no fixed point')
        ch = max(abs(float((a/b).mid())-1) for a, b in zip(N, B)); B = N
        if ch < tol: break
    return B
def first_guess(geo): return [arb(4+2*i if geo == 'R' else 3+i) for i in range(SIZE_OF_TABLE[geo])]

ROWS = [('R', 18, '0'), ('R', 20, '0.5'), ('R', 27, '0.8'), ('R', 35, '0.9'), ('R', 54, '0.96'), ('S', 12000, '0'), ('S', 17000, '0.5'), ('S', 38000, '0.8'), ('S', 78000, '0.9')]
END = {('R', '0'): 210, ('R', '0.5'): 210, ('R', '0.8'): 500, ('R', '0.9'): 500, ('R', '0.96'): 500, ('S', '0'): 3300000, ('S', '0.5'): 4600000, ('S', '0.8'): 18500000, ('S', '0.9'): 18500000}
CONTROL = [('R', 17, '0'), ('R', 19, '0.5'), ('R', 18, '0.5'), ('R', 45, '0.96'), ('S', 10500, '0'), ('S', 14500, '0.5'), ('S', 38000, '0.9')]
def name(geo, lo, hi, zs): return ('range R >= %d, n = %d..%d' % (2*lo-1, lo, hi) if geo == 'R' else 'spin S, M = 2S = %d..%d' % (lo, hi))+', zeta_* = '+zs
def read_tables():
    out = []
    for l in open(os.path.join(HERE, 'tables.txt')):
        w = l.split()
        if w and w[0] in 'RS': out.append((w[0], int(w[1]), int(w[2]), w[3], [dec(x) for x in w[4:]]))
    return out

if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'rows'
    if mode == 'tables':
        from time import time
        f = open(os.path.join(HERE, 'tables.txt') if len(sys.argv) < 3 else sys.argv[2], 'w')
        f.write('# case, sizes from..to, zeta_*, then the numbers B_T for the blocks T_0, T_1, ... (64 in case R, 61 in case S)\n')
        for geo, lo0, zs in ROWS:
            lo = lo0; ratio = 1.0; B = first_guess(geo); t0 = time(); cnt = 0
            while lo <= END[geo, zs]:                          # the row itself, then growing intervals
                hi = max(lo, int(lo*ratio)); c = Case(geo, lo, hi, zs); ok = False
                try:
                    N = fixed_point(c, B, 30, 2e-4 if ratio == 1 else 2e-3); T = [dec('%.6g' % (1.01*float(b.mid()))) for b in N]; c.set_table(T); o = c.small(); ok = all(bool(x[0]/y < dec('0.9975')) for x, y in zip(o, T))
                except ValueError: ok = False
                if ok: f.write(' '.join([geo, str(lo), str(hi), zs]+['%.6g' % (1.01*float(b.mid())) for b in N])+'\n'); f.flush(); B = N; lo = hi+1 if geo == 'R' or ratio == 1.0 else hi; ratio = 1.03 if ratio == 1 else min(ratio**1.6, 3.0); cnt += 1
                elif hi == lo: print('no table at', geo, lo, zs); break
                else: ratio = ratio**0.4
                if geo == 'S' and hi >= END[geo, zs]: break
            print(geo, zs, 'intervals', cnt, 'to', hi, '%.0f s' % (time()-t0), flush=True)
        print('RESULT TABLES WRITTEN'); sys.exit()
    if mode == 'control':
        res = []
        for geo, lo, zs in CONTROL:
            c = Case(geo, lo, lo, zs)
            try: B = [dec('%.6g' % (1.01*float(b.mid()))) for b in fixed_point(c, first_guess(geo))]; res.append(certify(c, B, name(geo, lo, lo, zs)))
            except ValueError as x: print(name(geo, lo, lo, zs)+':', x, 'REFUSED', flush=True); res.append(False)
        c = Case('S', 17000, 17000, '0.5'); T = [t for t in read_tables() if t[:4] == ('S', 17000, 17000, '0.5')][0][4]; T = [T[0]*dec('0.98')]+T[1:]; res.append(certify(c, T, 'table with B_0 lowered by two per cent, '+name('S', 17000, 17000, '0.5')))
        print('RESULT CONTROLS REFUSED' if not any(res) else 'RESULT CONTROL ACCEPTED (BAD)'); sys.exit()
    tabs = read_tables(); res = []
    if mode == 'rows':
        for geo, lo, zs in ROWS:
            t = [t for t in tabs if t[:4] == (geo, lo, lo, zs)]; res.append(bool(t) and certify(Case(geo, lo, lo, zs), t[0][4], name(geo, lo, lo, zs)))
        print('RESULT PASS' if all(res) else 'RESULT FAIL'); sys.exit()
    if mode == 'chain':
        for geo, lo0, zs in ROWS:
            at = lo0
            for t in tabs:
                if t[0] != geo or t[3] != zs: continue
                if t[1] > at+(geo == 'S'): print('HOLE before', t[1]); res.append(False)
                res.append(certify(Case(geo, t[1], t[2], zs), t[4], name(geo, t[1], t[2], zs))); at = t[2]+(1 if geo == 'R' else 0)
            full = at > END[geo, zs] if geo == 'R' else at >= END[geo, zs]; res.append(full); print('   chain %s zeta_* = %s: from %d to %d %s' % (geo, zs, lo0, at-(1 if geo == 'R' else 0), 'complete' if full else 'NOT COMPLETE'), flush=True)
        print('RESULT PASS' if all(res) else 'RESULT FAIL')
