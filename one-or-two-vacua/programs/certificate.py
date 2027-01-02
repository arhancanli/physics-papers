# CERTIFICATE (ball arithmetic, python-flint). Units: fermion mass 1, g = 1/M, a = lattice spacing <= A0. Every constant and table entry of the paper.
# Names as in the paper. An "upper bound" below is the exact upper end of a ball. Writes ALL OK or FAIL.
import sys
from flint import arb, acb, ctx
ctx.prec = 500
up = lambda x: arb(arb(x).upper()); lo = lambda x: arb(arb(x).lower())
Q = lambda s: arb(s)                       # decimal strings are enclosed
def hull(p, q): p, q = arb(p), arb(q); return p.union(q)
pi = arb.pi(); A0 = Q('1.75'); C0 = Q('0.1812'); ok = True
def need(name, cond):
    global ok
    if not cond: ok = False; print('FAIL', name)
mstar = lo(A0.asinh()/A0)
def integ(f, p, q): return acb.integral(lambda z, _: f(z), acb(p), acb(q)).real
# ---- constants of Lemma 8 (sea) ----
def constants():
    n = 20000                               # .3624 D >= sin^2(D/2) on [0, pi]; near 0 sin^2(D/2) <= D^2/4
    need('.3624', all(bool(Q('0.3624')*D >= (D/2).sin()**2) for D in (hull(pi*j/n, pi*(j+1)/n) for j in range(n//4, n))) and bool(pi/4/4 < Q('0.3624')))
    cst = arb(0)                            # staggered mean: (a/32)(1 - c)^2/(1+2a^2), c = sqrt2 a/sqrt(1+2a^2)
    for j in range(20000):
        a = hull(A0*j/20000, A0*(j+1)/20000); w = 1+2*a*a; cst = cst.max(up(a/32*(1-arb(2).sqrt()*a/w.sqrt())**2/w))
    K = 16*C0; J = arb(0); TV = arb(0); xm = Q('1.1656'); Jb = []; cells = [A0*j/240 for j in range(6, 241)]
    F1 = lambda x: integ(lambda z: 1/z.sinc()**4, 0, x); F2 = lambda x: integ(lambda z: z*z/z.sin()**4, x, pi/2)
    edge = (pi/2)**4*C0**2/pi**2            # part of the integral between pi/a1 and pi/a, for a < a1, per unit of a1 - a
    need('tan x - 2x changes sign at 1.1656', bool(Q('1.1655').tan() < 2*Q('1.1655')) and bool(xm.tan() > 2*xm))
    fq = lambda a, x: C0**2*a*a/4*x*x/x.sin()**4
    prev = arb(0)
    for a in cells:                         # cell (prev, a]
        if bool(a > Q('1.08')):             # here pi/a < 2.9088: the bound 1/256 is used for all k
            x = pi/2; v = 2/(pi*a)*F1(x)/256 + (pi/2)**4/256*(1/prev-1/a); J = J.max(up(v)); TV = TV.max(up(2*((pi/2)**4-1)/256)); prev = a; continue
        x = K*a/2; v = 2/(pi*a)*(F1(x)/256 + C0**2*a*a/4*F2(x)) + edge*(a-prev); J = J.max(up(v)); Jb.append(float(up(v)))
        top = (x/x.sin())**4/256; end = fq(a, pi/2)
        # total variation over the circle of the bound of S(k)^2: piece 1 rises, piece 2 falls until xm, then rises; all three values grow with a
        mid = arb(1)/256 if bool(prev*K/2 > xm) else fq(prev, xm); t = (end-mid) if bool(prev*K/2 > xm) else (top-arb(1)/256)+(top-mid)+(end-mid); TV = TV.max(up(2*t)); prev = a
    # V/L on the sea, all k (k = 0 included), for e^-12 <= a <= A0, rings L >= 37.5
    W = arb(0); prev = arb(-12).exp(); F3 = lambda x: integ(lambda z: 1/z.sinc()**2, 0, x); G3 = lambda x: -(-x*x.cot()+x.sin().log())
    steps = [(arb(-12)+j*(A0.log()+12)/400).exp() for j in range(1, 401)]; l0 = prev
    for a in steps:                         # cell [prev, a]: (k/khat)^2 at a, integral up to pi/prev
        x = K*a/2; big = bool(a > Q('1.08')); v = (2/(pi*a)*F3(pi/2)/16 if big else 2/(pi*a)*F3(x)/16 + C0/pi*G3(x)) + C0/pi*(pi/2)**2*(a/prev).log(); rise = 2*Q('0.16'); rho2 = (1-(1+1/(2*prev*prev))**Q('-0.5'))**2/16
        sm = (arb(1)/16 + (rise if bool(a > Q('0.01')) else Q('0.01')))/Q('37.5'); W = W.max(up(v+rho2+sm)); prev = a
    low = (arb(1)/16*K + C0*(8-K.log()))/pi*(1+arb(10)**-4)          # |k| <= e^8, a <= e^-12 (Lemma 9)
    return cst, J, TV, W, up(low), Jb
from math import comb
binom = lambda j: arb(comb(2*j, j))
def tail_D(y): t = 16*y*y/4; return hull(0, up(arb(400)/8*t**400/(1-t)**2))     # C(2j,j)^2 <= 16^j
# ---- Lemma 9: the three sums ----
def lemma4():
    k1 = arb(8).exp(); q = (1+1/Q('37.5')).sqrt(); h = arb(1)/(1-Q('0.19'))*(1+arb(10)**-3)    # khat >= .9 |k|
    need('khat >= .9 k', bool((pi/4).sin()/(pi/4) > Q('0.9')))
    s1 = (2/pi*h*2*C0*pi.sqrt() + q*8/pi*h*C0.sqrt())/k1.sqrt() + Q('0.4')/k1
    s2 = 2*C0/pi*(pi/4+arb(2).log()/2)*(1+arb(10)**-3)
    s3 = 4*C0.sqrt()/pi*(pi/2)**2*2*(arb(2).sqrt()-1)/pi.sqrt()*q*arb(-6).exp()
    s4 = arb(-6).exp()/arb(8).sqrt()/Q('6.1')/arb(2).sqrt() + 2*arb(-12).exp()
    return up(s1+s2+s3+s4)
# ---- the two-level rule ----
def lem_squeeze(S1, S2, G):
    G = up(G).max(arb(0))
    if not (bool(G < Q('0.25')) and bool(S1 < 3-2*G)): return None
    s = up(G/(1-2*G)); S = lo(S2-s*s); return (s, lo((S/2).sqrt()), lo((S-1).sqrt()), S) if bool(S > 1) else None
def tail(v, e, t):
    if not (bool(t < Q('0.55')) and bool(v <= Q('0.04'))): return None
    r = Q('0.4')
    for _ in range(40): r = up((v*(1-r)+e*t*t/(1-r))/(1-r-t)).min(r) if not fine else up((v*(1-r)+e*t*t/(1-r))/(1-r-t)).min(r).min(up((v+3*r*r+(e*t*t+2*t*r*r)/(1-r)**2)/2))
    return up(r)
fine = True
def step(D, nu):                            # data at (n, b) -> data at (2n, 2b), for every even n with 2 + 1/n <= nu
    u, d, e1, e2, v = D; c = 1-d; q2 = 1+c*c; S2 = lo((1-v)*q2*q2/2); S1 = up((1+e1)*(2+u)**2/2); G = S1-S2
    if fine and bool(2*(1-v)*c*q2 >= (1+e1)*(2+u)): G = (1+e1)*(2-d+u)**2/2-S2
    A = lem_squeeze(S1, S2, G)
    if A is None: return None
    s, x0, x1, S = A; o = up(1-c**nu+u*u)
    if not bool(x0**nu+x1**nu-s*s > o*o): return None
    x = lo(1-(s*s+o*o)/x0**nu)
    if not bool(x > 0): return None
    d1 = up(1-x); u1 = up((s/x0)**2); q = 1-d1; z = up(s/x0); t1 = up((2+s*s)/q2**2); t2 = lo(1-((1+v)/(1-v))**2/2); dn = up(1-q.sqrt())
    for it in range(4 if fine else 1):
        T1 = up((1+e2)*(2+z)**2/2); T2 = lo(t2*(1+q)**2); G = T1-T2
        if fine and bool(4*t2*q.sqrt()*(1+q) >= (1+e2)*(2+z)): G = (1+e2)*(2-dn+z)**2/2-T2
        B = lem_squeeze(T1, T2, G)
        if B is None: return None
        s2 = B[0]; E1 = up(2*(2+s2*s2)/(1+q)**2-1); r = tail(v, E1, t1)
        if r is None: return None
        rp = up(2*r*r/(1-v)); t2 = t2.max(lo((1-rp)**2/2)) if fine else t2
    DD = E1+1-(1-rp)**2; E2 = up(4*DD/(1-rp)**2+8*rp**4/(1-rp)**4); v4 = up(1-(S/(2+u**4))**2); c4 = 1+c**4; t4 = up((2+s**4)/c4**2); e4 = up(2*(2+s2**4)/(1+q*q)**2-1)
    r4 = tail(v4, e4, t4)
    if r4 is None: return None
    rr = up(2*r4*r4/(1-v4)); return u1, d1, E1, E2, up(1-(1-rr)**2)
def run(D, nu):
    D = tuple(up(x) for x in D); seq = [D]
    while not all(bool(x <= Q('1e-4')) for x in seq[-1]):
        N = step(seq[-1], nu)
        if N is None or len(seq) > 14: return None
        seq.append(N)
    return seq
def slack(D, nu):                           # largest common factor (steps of .01) for which the rule still closes
    k = 100
    while k < 800 and run([x*(k+1)/100 for x in D], nu): k += 1
    return k/100
# ---- start data, Section 7 ----
class Start:
    def __init__(s, M, Th, lam, sp, eta, K, pieces=6):
        s.M = arb(M); s.g2 = 1/s.M**2; s.Th = Q(Th); s.L0 = Q(lam)*s.M; s.sp = Q(sp); s.eta = Q(eta); s.K = K; s.nmin = int(float(lo(s.L0/A0)))+1; s.nmin += s.nmin % 2; s.k = 1+1/arb(s.nmin); out = []
        for i in range(pieces):
            s.L = hull(s.L0+2*A0*i/pieces, s.L0+2*A0*(i+1)/pieces); out.append(s.data())
        s.D = tuple(up(max((o[j] for o in out), key=lambda x: float(x))) for j in range(5)); s.info = [max(float(up(o[5][j])) for o in out) for j in range(6)]
    def R(s, mu, sp=None, eta=None):
        sp = s.sp if sp is None else sp; eta = s.eta if eta is None else eta; gL = s.g2*s.L*mu; D1 = 2*(1-eta)-Q('0.46')*gL-sp; D2 = 4*(1-eta)-Q('0.63')*gL-sp
        need('D1 > 0', bool(D1 > 0)); cs = s.K['J']+s.K['TV']/s.L0; return (arb(1)/16+(arb(1)/4+s.K['cst'].sqrt())**2)/D1+4*cs/D2+arb(10)**-6, D1
    def delta(s, mu, sp=None, eta=None): return s.g2**2*s.L*mu/4*s.R(mu, sp, eta)[0]
    def eps(s): return up(100*s.L0**2*(-mstar*(s.L0-A0)).exp())            # finite size, decreasing in the length
    def rho(s, t, mu):                       # ring of length mu L at inverse temperature t b
        D1 = s.R(mu)[1]; gL = s.g2*s.L*mu; T = s.b*t; x = lo(T*gL*(1-s.g2/(4*D1))); lev = sum((2*(-x*j*(j+1)/2).exp() for j in range(1, 30)), arb(0))+arb(10)**-60
        tau = s.eta*T; P = 2*(-tau).exp()+s.L*mu/2*tau.bessel_k(1)           # sum over p of exp(-tau omega_p) <= 2 e^-tau + (L/2) K_1(tau)
        return up(lev+(-T*(s.sp-gL/8)).exp()*(1+(2*pi/(T*gL)).sqrt())*(2*P).exp())
    def data(s):
        s.b = s.Th/(s.g2*s.L); be = s.b*s.eps(); y = s.b*s.delta(1); m2 = 2*s.k; y2 = s.b*s.delta(hull(2, m2)); r1 = s.rho(1, 1); q = 1+r1/2
        p = up(1-(-(2*y+4*be)).exp()/q**2); o = up((1-(-(y2/2+be)).exp()+s.rho(arb(1)/2, hull(2, m2)))*(y2/2+be/2).exp()*((y+3*be).exp()*q)**s.k)
        Y = lambda z: ((1-p)*z*z/2-1)/(z-1); z1 = 2-o; z2 = 2/(1-p); d = up(1-Y(z1)); u = up(z1-1-Y(z1)).max(up(z2-1-Y(z2)))
        need('kappa_1 simple and negative', bool(1-d > u) and bool(u < 1-o)); w = y+2*be; f = (2*w).exp()
        e1 = up(w*w/4+2*(f*r1)**2); r2 = s.rho(2, 1); e2 = up(w*w+2*(f*r2)**2); v = up(2*s.rho(1, 2)); return u, d, e1, e2, v, (y, r1, p, o, be, d)
def half_sizes(D, nu):                       # ring of N links, 2 n_j <= N <= 4 n_j: tail and difference of the two weights at b_j and 2 b_j (Lemma 6, Section 8)
    u, d, e1, e2, v = D; c = 1-d; q2 = 1+c*c; S2 = (1-v)*q2*q2/2; S1 = (1+e1)*(2+u)**2/2; s, x0, x1, S = lem_squeeze(S1, S2, S1-S2); o = up(1-c**nu+u*u); q = lo(1-(s*s+o*o)/x0**nu); z = s/x0
    t2 = lo(1-((1+v)/(1-v))**2/2); T1 = (1+e2)*(2+z)**2/2; T2 = t2*(1+q)**2; s2 = lem_squeeze(T1, T2, T1-T2)[0]
    v5 = up(1-(S/2)**2/(1+u*u/2)**2); t = up((2+s*s)/(1+c**4)**2); e = up(2*(2+s2*s2)/(1+q*q)**2-1); r = tail(v5, e, t); D1 = up((2*t-(1-r)**2).max(arb(0)).sqrt()); rp = up(2*r*r/(1-v5)); D2 = up((1+e-(1-rp)**2).max(arb(0)).sqrt()); return r, D1, rp, D2, up(z)
def after(s, seq, nu):
    while len(seq) < 9: seq.append(step(seq[-1], nu))
    M = s.M; bmax = up(s.Th*M*M/s.L0); Lmax = up(s.L0+2*A0); res = []
    j0 = 4
    for j in range(j0, 8):
        r, D1, rp, D2, z = half_sizes(seq[j], nu); bj = 2**j*bmax; u, d = seq[j][0], seq[j][1]
        gap = lo((1/(2*r/(1-r))).log()/bj*M)                                  # E_2 - E_0 in units g
        spl = up((D2/(1-rp)).atanh()/(2**j*s.Th*M*M/Lmax)*M); allow = lo((-arb(2)**(j+2)*Lmax/M/6).exp())
        need('splitting j=%d' % j, bool(spl < allow)); kink = lo(((1/(1-(1-d)**4+u*u)).log()+((1-r)/2).log())/bj*M); res.append((float(gap), float(kink), float(spl), float(allow)))
    return res
def order(s, seq, nu):                       # the mean field, uniformly in the spacing
    best = None
    for sp in ('0.3', '0.4', '0.45', '0.5', '0.6'):
        gL = s.g2*s.L*32
        if not bool(2-Q('0.46')*gL-Q(sp) > Q('0.5')): continue
        de = s.delta(32, Q(sp), arb(0)); gap = lo(gL*(1-3*s.g2)).min(lo(Q(sp)-gL/8))
        if not bool(gap > 0): continue
        ze = up((de+4*s.eps())/gap); sg = (1/(8*s.L0)).sqrt(); G = lo(arb(1)/4-sg*sg*3/2-Q('7.2')*sg*ze.sqrt()-2*ze); best = G if best is None else best.max(G)
    if best is None: return None
    G = best; L = [float(G)]
    for j in range(3, 8):
        r, D1, rp, D2, z = half_sizes(seq[j], nu); ex = Q('0.5')-Q('1.1')/2**(j+1); u1, d1 = seq[j+1][0], seq[j+1][1]; A = lambda u, d, g: Q('3.5')*d+3*u**g
        dm = up((2*(3*u1**ex+Q('2.2')*d1)+2*r+2*D1)/(1-r))
        if j > 3: G = lo(G-A(seq[j][0], seq[j][1], Q('0.9'))-2*r-D1*dm/2)
        G = lo(G-2*rp-D2*dm/2-A(u1, d1, ex)); L.append(float(G))
    return L, float(lo((G-arb(10)**-5).sqrt()))
if __name__ == '__main__':
    cst, J, TV, W, low, Jb = constants(); K = dict(cst=up(Q('0.0032')), J=up(Q('0.0092')), TV=up(Q('0.067')))
    print('sea: c_st <= %.6f  J <= %.5f  total variation <= %.4f  V/L <= %.4f (.86)  |k|<=e^8 part <= %.4f (.46)  m* >= %.4f' % (float(cst), float(J), float(TV), float(W), float(low), float(mstar)))
    need('.0032', bool(cst <= K['cst'])); need('.0092', bool(J <= K['J'])); need('.067', bool(TV <= K['TV'])); need('.86', bool(W <= Q('0.86'))); need('.458', bool(low <= Q('0.458'))); need('m*', bool(mstar >= Q('0.7576')))
    def Delta(y): return sum((arb(j)/8*arb(2*j).bin(j)**2*(y*y/4)**j if False else arb(j)/8*binom(j)**2*(y*y/4)**j for j in range(1, 400)), arb(0))+tail_D(y)
    a1, a2 = Delta(Q('0.482')), Delta(arb(2)/7); print('contours: Delta(.482) = %.5f, Delta(1/3.5) = %.5f, so e_0 >= %.4f for m a >= 1.75' % (float(a1), float(a2), float((1-2*a2)/2)))
    need('Delta', bool(a1 < arb(1)/2) and bool(1/(2*Q('1.0374')) < Q('0.482')) and bool((1-2*a2)/2 > Q('0.48')))
    l4 = lemma4(); print('Lemma 9: %.4f (.168)' % float(l4)); need('.168', bool(l4 <= Q('0.168'))); need('.46', bool(Q('0.229')+Q('0.168')+Q('0.042')+Q('0.001') <= Q('0.46')) and bool(Q('0.229')+2*Q('0.168')+Q('0.042')+Q('0.001') <= Q('0.63')))
    for fine in (False, True):
        print('rule: %s' % ('sharper form' if fine else 'simple form'))
        for M in ('18', '20', '22', '24.5', '25', '26', '30', '40', '50', '100', '1000'):
            s = Start(M, '10.5', '1.5', '0.15', '0.05', K); nu = 2+1/arb(s.nmin); seq = run(s.D, nu); D = [float(x) for x in s.D]
            print('M %-5s n>=%d y %.2e rho %.1e p %.2e o %.2e b.eps %.1e | u %.2e d %.2e e1 %.1e e2 %.1e v %.1e | %s' % ((M, s.nmin)+tuple(s.info[:5])+tuple(D)+('closes, %d steps, slack %.2f' % (len(seq)-1, slack(s.D, nu)) if seq else 'does not close',)), flush=True)
            if fine and float(s.M) >= 25: need('closing at %s' % M, seq is not None)
            if seq and fine and float(s.M) >= 25:
                L = s.L; s.L = hull(s.L0, s.L0+2*A0); q = after(s, list(seq), nu); print('    gap/g, charge/g, splitting/g (allowed): '+'; '.join('%.3f %.3f %.0e (%.0e)' % x for x in q[:3]))
                sq = list(seq)
                while len(sq) < 10: sq.append(step(sq[-1], nu))
                bm = s.Th*s.M**2/s.L0; un = []       # bounds for ALL j >= j0 at once, units g: gap and charge, from max <= mu, mu' <= 2400 mu^2
                for j0 in (2, 3, 4):
                    mu = up(max(sq[j0], key=lambda x: float(x))); un.append((j0, float(mu), float(lo((1/(2400*mu)).log()/(2**j0*bm)*s.M)) if bool(mu <= Q('1e-4')) else 0., float(up(2**(j0+1)*(s.L0+2*A0)/s.M)), float(lo((1/(2400*mu)).log()/(2**(j0+2)*(s.L0+2*A0)/s.M)))))
                print('    for all larger rings, j0: largest number, gap and charge/g >=, from length*g on, rate of the splitting/g: '+'; '.join('%d: %.1e %.3f %.1f %.3f' % x for x in un))
                w = order(s, sq, nu); print('    order', 'not reached' if w is None else ' '.join('%.4f' % x for x in w[0])+'  e_0 >= %.4f' % w[1]); s.L = L
                need('gap, charge and order at %s' % M, min(x[0] for x in q) >= .17 and min(x[1] for x in q) >= .17 and un[2][2] >= .17 and un[2][3] <= 53 and un[2][4] >= 1/6 and w[1] >= .478)
    fine = True; nu = 2+1/arb(36)
    for x in ('1e-4',):                      # Lemma 5 at the corner, and the region of attraction
        N = step(tuple([up(Q(x))]*5), arb(5)/2); print('corner 1e-4 -> ', ' '.join('%.2e' % float(y) for y in N)); need('corner', all(bool(y <= 2400*Q(x)**2) for y in N))
    print('ALL OK' if ok else 'FAILED')
