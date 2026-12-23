# Program 2: the numbers of Theorems A and B once more, in interval arithmetic (mpmath.iv, 50 digits). Written separately from chain_ball.py;
# imports nothing from it. Combinatorial constants are counted on the graph itself, spin constants by enumeration of the spin values,
# the integrals over imaginary time are checked against Riemann sums, own trial vector, own free numbers h and C_*.
import sys, json, resource
from math import comb
from fractions import Fraction as Fr
from itertools import product
from mpmath import iv, mp
iv.dps = 50; mp.dps = 50
Q = lambda x: iv.mpf(x.numerator)/iv.mpf(x.denominator) if isinstance(x, Fr) else iv.mpf(x)
top = lambda x: iv.mpf(x.b); mid = lambda x: iv.mpf(mp.mpf(x.mid.a)); lo = lambda x: float(mp.mpf(x.a)); sq = iv.sqrt
smaller = lambda x, y: top(x) if x.b <= y.b else top(y)
larger = lambda x, y: x if x.a >= y.b else (y if y.a >= x.b else iv.mpf([min(x.a, y.a), max(x.b, y.b)]))
class No(Exception): pass
def must(c, why):
    if not c: raise No(why)
# ------------------------------------------------------------------ the graph
SG = lambda x, y: 0 if x == y else (1 if (x-y) % 5 in (1, 4) else -1)
def graph(L):
    B = list(product(range(L), repeat=3)); dist = lambda a, b: sum(min((x-y) % L, (y-x) % L) for x, y in zip(a, b)); O = (0, 0, 0); X = (1, 0, 0)
    adj = lambda i, j: i != j and dist(i[0], j[0]) <= 1; sites = [(b, x) for b in B for x in range(5)]
    kind = lambda i, j: 't' if i[0] == j[0] else 'l'
    o = (O, 0); nb = [j for j in sites if adj(o, j)]; far = [k for k in sites if k != o and (adj(o, k) or dist(O, k[0]) <= 2)]
    common = {}
    for tag, k in (('in', (O, 1)), ('ex', (X, 1))):           # o is broken with partner k and moves to i, a neighbour of both
        c = {}
        for i in nb:
            if i != k and adj(i, k): z = (kind(o, i), kind(i, k)); c[z] = c.get(z, 0)+1
        common[tag] = c
    near = [b for b in B if dist(b, O) <= 1 or dist(b, X) <= 1]
    return dict(deg=len(nb), t=sum(kind(o, j) == 't' for j in nb), l=sum(kind(o, j) == 'l' for j in nb), far=len(far)-1, common=common, blocks=len(near))
G4, G6 = graph(4), graph(6); assert G4['far'] <= G6['far'] and all(G4[k] == G6[k] for k in ('deg', 't', 'l', 'common', 'blocks'))
assert G6['common'] == {'in': {('t', 't'): 3, ('l', 'l'): 30}, 'ex': {('t', 'l'): 4, ('l', 't'): 4}}
assert all(SG(2*x % 5, 2*y % 5) == -SG(x, y) for x in range(5) for y in range(5)) and all(sum(SG(x, y) for y in range(5)) == 0 for x in range(5))
assert sum(SG(x, y)*SG(y, z)*SG(z, x) for x in range(5) for y in range(5) for z in range(5)) == 0
# ------------------------------------------------------------------ spins: the largest values (coefficient of 1, coefficient of D)
half = Fr(1, 2)
def block_max(n):      # sum_{x<y}(S1S1+S2S2-D S3S3+D/4) for n spins 1/2 is a+bD with total spin s and third component z
    s0 = Fr(n % 2, 2); out = []
    s = s0
    while s <= Fr(n, 2):
        z = s0
        while z <= s: out.append((half*(s*(s+1)-z*z)-Fr(n, 4), -half*(z*z-Fr(n, 4))+Fr(n*(n-1), 8), z)); z += 1
        s += 1
    return out
star = max(s*(a+1) if s <= a else a*(s+1) for s in [Fr(k, 2) for k in range(6)] for a in [Fr(k, 2) for k in range(31)])   # -S0.(S1+..+S6)
assert star == Fr(40) and max(z[0]+z[1] for z in block_max(5)) == Fr(6)          # 25/4 - 1/4 for five sites
# ------------------------------------------------------------------ closed walks and the integrals over the wave vector
NN = 750; walk = lambda n: sum(comb(2*n, 2*j)*comb(2*j, j)*comb(2*n-2*j, n-j)**2 for j in range(n+1))
MO = [iv.mpf(walk(n))/iv.mpf(6)**(2*n) for n in range(NN+5)]
WA = sq(iv.mpf(6))/(32*iv.pi**3)*iv.gamma(Q(Fr(1, 24)))*iv.gamma(Q(Fr(5, 24)))*iv.gamma(Q(Fr(7, 24)))*iv.gamma(Q(Fr(11, 24)))
rem = WA-sum(MO[:NN+1], iv.mpf(0)); assert rem.a > 0
vpoly = [Fr(3, 16), Fr(8, 16), Fr(6, 16), Fr(0), Fr(-1, 16)]; nv = Q(sum(abs(c) for c in vpoly))
conv = lambda P, R: [sum((P[i]*R[k-i] for i in range(len(P)) if 0 <= k-i < len(R)), Fr(0)) for k in range(len(P)+len(R)-1)]
def mean(P):
    b = iv.mpf(1); s = iv.mpf(0)
    for n in range(2*NN+1):
        for j, c in enumerate(P):
            if c and (n+j) % 2 == 0: s += b*Q(c)*MO[(n+j)//2]
        b = b*iv.mpf(2*n+1)/iv.mpf(2*n+2)
    e = b*rem*Q(sum(abs(c) for c in P)); return s+iv.mpf([-e.b, e.b])
one = Fr(1); J_v, J_p, J_pp, J_m = mean(vpoly), mean(conv(vpoly, [one, one])), mean(conv(vpoly, [one, 2*one, one])), mean(conv(vpoly, [one, -2*one, one]))
def over_one_minus():  # E[v/(1-g)] = W - E[(1-v)/(1-g)], long division
    a = [1-vpoly[0]]+[-c for c in vpoly[1:]]; q = []; s = Fr(0)
    for c in a[:-1]: s += c; q.append(s)
    assert s+a[-1] == 0
    return WA-sum((Q(c)*MO[n//2] for n, c in enumerate(q) if n % 2 == 0), iv.mpf(0))
J_w = over_one_minus()
# ------------------------------------------------------------------ one site
class Site:
    def __init__(o, model, V, u):
        o.glue = model == 'B'
        if not o.glue: o.terms = [(Fr(1), Fr(1), 1)]; o.ga = iv.mpf(1); o.w = iv.mpf(1); amp = [(iv.mpf(1), iv.mpf(1))]; sgn = [1]
        else:
            o.w = sq(1+Q(V)**2/4); o.ga = o.w-1-Q(u)/2; must(o.ga.a > 0, 'Gamma <= 0'); c = (1+1/o.w)/2; amp = [(c, o.ga), (1-c, o.ga+2)]; sgn = [1, -1]
        o.amp = [(a*s, g) for (a, g), s in zip(amp, sgn)]                               # rho(s)=sum a exp(-g s)
        sigma = sum((a*b/(g+k) for a, g in o.amp for b, k in o.amp), iv.mpf(0)); dd = sum((abs(a)*abs(b)/(g+k) for a, g in o.amp for b, k in o.amp), iv.mpf(0))
        o.J0 = 4*sigma; o.D = dd/sigma
    def integral(o, l, kernel):                                                         # kernels: rho, rho^2, rho e^{-Gs}, rho e^{-Gs}(l-s)/2
        f = lambda g: (1-iv.exp(-g*l))/g; h = lambda g: (l-f(g))/g/2
        if kernel == 'rr': return sum((a*b*f(g+k) for a, g in o.amp for b, k in o.amp), iv.mpf(0))
        return sum((a*{'r': f(g), 'rG': f(g+o.ga), 'rc': h(g+o.ga)}[kernel] for a, g in o.amp), iv.mpf(0))
    def riemann(o, l, kernel, n=400):                                                   # used at U=0, where all four integrands decrease
        r = lambda s: sum((a*iv.exp(-g*s) for a, g in o.amp), iv.mpf(0))
        g = {'r': r, 'rr': lambda s: r(s)**2, 'rG': lambda s: r(s)*iv.exp(-o.ga*s), 'rc': lambda s: r(s)*iv.exp(-o.ga*s)*(l-s)/2}[kernel]
        val = [g(l*k/n) for k in range(n+1)]; s = sum(val, iv.mpf(0)); return iv.mpf([((s-val[0])*l/n).a, ((s-val[-1])*l/n).b])
# ------------------------------------------------------------------ the chain
def trial(b):                                                                            # y on S3=1/2,3/2,5/2, symmetric; maximise 3 s1^2 - b s33
    import numpy as np
    A, C = np.meshgrid(np.arange(501)/500, np.arange(501)/500, indexing='ij'); n = 1+A*A+C*C
    f = 3*((3+2*8**.5*A+2*5**.5*A*C)/(2*n))**2-b*(.25+2.25*A*A+6.25*C*C)/n; i, j = np.unravel_index(f.argmax(), f.shape)
    a, c = Fr(int(i), 500), Fr(int(j), 500); n = Q(1+a*a+c*c)
    return (3+2*sq(iv.mpf(8))*Q(a)+2*sq(iv.mpf(5))*Q(a*c))/(2*n), Q(Fr(1, 4)+Fr(9, 4)*a*a+Fr(25, 4)*c*c)/n
def evaluate(model, lam, r, V=Fr(0), u=Fr(0), TJ=Fr(0), l=Fr(1), alpha=Fr(2, 5), th=Fr(3, 4), share=Fr(1, 100), riem=False):
    o = Site(model, V, u); la = Q(lam); t = sq(Q(r))*la; J = o.J0*la**2; hot = TJ > 0; T = Q(TJ)*J; D = o.D
    d, nt, nl, far = G6['deg'], G6['t'], G6['l'], G6['far']; t2 = nt*t**2+nl*la**2; ta = sq(t2); t1 = nt*t+nl*la
    shift = Q(Fr(2303, 10))*T; eps0 = iv.mpf(10)**(-40) if hot else iv.mpf(0); must((o.ga-shift).a > 0, 'temperature')
    lin = lambda ab: Q(ab[0])+Q(ab[1])*D
    # blocks: e = a+bD-(1+D)/2 z^2 with the largest total spin
    inner = Q(r)*lin(max(((z[0]+z[2]**2/2, z[1]+z[2]**2/2) for z in block_max(5)), key=lambda ab: ab[0]+ab[1]))
    aniso = Q(r)*(1+D)/2; const = 3*25*D/4; cross = Q(star)/2+const                       # three bonds per block, each bond in two stars
    left = aniso-3*(D-1); right = aniso-3*D; must(left.a >= 0 and right.a >= 0, 'in-block hopping too small (D_r<0)')
    s1, s33 = trial(float(mp.mpf(aniso.mid.a))); trialE = inner+const+3*s1**2-aniso*s33
    w12 = Fr(G6['blocks']*5*2, 5*2)                                                       # 60 sites, 2 e_1 J'/5 each, divided by 2 Gamma
    nu = Q(w12)*trialE*J/o.ga; must(nu.b < 1, 'nu')
    c_in = G6['common']['in'][('t', 't')]*t+G6['common']['in'][('l', 'l')]*la*Q(alpha); c_ex = G6['common']['ex'][('t', 'l')]*t+G6['common']['ex'][('l', 't')]*la/Q(alpha)
    cst = top(larger(c_in, c_ex)); hm = o.J0*(1+D)/2; dbl = 2 if o.glue else 1             # -h_b <= tau_b^2 hm; loss factor of the harmonic mean
    def en(x):
        ep = cst+t1**2/(x*o.ga); y = x-(ep+t1)/o.ga; must(y.a > 0, 'theta too small'); a0 = 1/(x-ep/o.ga); a1 = 1/y-a0
        return a0, Q(Fr(5, 2))*t2*hm*dbl*((d-1)*(a0+a1)+far*a1)/J                          # sum of tau_b^2 per block = 5 tau^2/2
    def aux(p):
        q = sq(p); pair = lambda b: smaller(q, (b+2*ta*q)/(o.ga-shift/2)+eps0); g = (2*ta*q/(2*o.w-shift)+eps0)**2 if o.glue else iv.mpf(0)
        return q, pair, g, (10*4*t*pair(t)+75*4*la*pair(la))*sq(2*g)/J
    sh = Q(share) if hot else iv.mpf(0); ent = Q(TJ)*5*iv.log(2+(6 if o.glue else 2)*iv.exp(-sh*o.ga/T)) if hot else iv.mpf(0)
    p = top((2*ta/(o.ga-shift)+eps0)**2); a0, er = en(Q(th))
    for _ in range(300):
        q, pair, g, x3 = aux(p); z2 = (1-5*(p+g))/4; z2 = z2 if z2.a > 0 else iv.mpf(0)
        k = (a0*(inner+cross-left*z2)+er*p+x3+ent-trialE*(1-nu))/(1-Q(th)-sh); must(k.a > 0, 'k'); new = top(k*J/(5*o.ga))
        if new.b >= p.a*(1-mp.mpf(10)**-14): break
        p = new
    q, pair, g, x3 = aux(p); z2 = (1-5*(p+g))/4; must(z2.a > 0, 'broken blocks'); k = 5*o.ga*p/J
    b0, eb = en(1-sh); near = ((trialE*(1-nu)-ent-eb*p-x3)/b0-inner-const+right*z2)/6
    l = Q(l)/o.ga; ker = {n: o.integral(l, n) for n in ('r', 'rr', 'rG', 'rc')}
    if riem:
        for n, z in ker.items(): y = o.riemann(l, n); assert y.a <= z.a and z.b <= y.b, n
    kap = 4*ker['rr']; base = inner-left*z2; gm = Q(Fr(17, 20)); xm = base+cross*(((1+gm)/2)**2 if not o.glue else (1+gm)/2)
    h = mid(sq(xm/k)*Q(Fr(21, 20))); c0, ec = en(h); fix = h*k+ec*p+x3; Cs = mid(fix+c0*xm); rt = sq(Cs); con = sq(o.J0/(6*kap))/4
    lin_part = c0*(base*J_v+(cross/2*J_p+Q(Fr(75, 8))*(D-1)*J_m if o.glue else cross/4*J_pp)); infra = con*(rt*J_v+(fix*J_v+lin_part)/rt)
    chi = la**2*kap; Tp = T/(1-2*l*T); therm = Tp/(6*chi)*J_w; O2 = 6*chi*Cs*J; ov = 2*l*(la*5*4*ker['r'])**2
    if hot: aa = ov/(4*chi*kap)*(nv*(3*Tp+2*sq(Tp**2+O2))+4*Tp); mult = 2*nv; SO = Q(Fr(5, 2))
    else: aa = ov/(4*chi*kap)*nv*2*sq(O2); mult = nv; SO = sq(Q(Fr(35, 8)))
    # overlap: hops at one block: 150 between blocks (weight lambda), 10 inside (weight 2t)
    ext, ins = 5*nl, 5*nt//2; cT = sq(ext*la**2+ins*(2*t)**2)+(1+sq(Q(Fr(3, 2))))*q*(ext*la+ins*2*t); Y = sq(5*(4*5+2*20*p))
    if hot: must((4*sq(Q(Fr(35, 8)))+10*sq(g)+40*q).b <= Y.a, 'endpoint')
    st = sq(iv.mpf(10))*SO; e = [ker['r']*st*(sq(30*p)+5*sq(2*g)), (ker['r']-ker['rG'])/o.ga*st*5*sq(iv.mpf(2))*ta*(1+2*q), ker['rc']*Y*cT,
        ker['rG']*Q(Fr(5, 2))*(10*2*sq(iv.mpf(2))*pair(t)+20*(p+pair(t)*sq(2*g))), ker['rG']*10*Q(Fr(5, 2))*sq(g)]
    es = mult*sum(e, iv.mpf(0))/kap; F = near-infra-therm-es-aa; way1 = (F/2 if hot else F)*kap/(5*4*ker['r']); rest = F-es/nv
    way2 = sq(rest) if rest.a > 0 else iv.mpf(0); amp = 2/o.w*(way2 if way2.a > way1.a else way1)-10*sq(g)
    return dict(F=F, amp=amp, rho=near, A=infra, AT=therm, e=es, ea=aa, p=p, pg=g, nu=nu, kB=k, e1=trialE, s1=s1, s33=s33, T=T)
def one_site_blocks():
    # Z^3 with one site per block, plain model, limit lambda -> 0 (floating point, remark in Section 10): near = lower bound of <S1 S1'> from the product state;
    # the double commutator of the bare operator is at least 2 e_1 (1+g)/2 with e_1 = 3/2, so the infrared term is at least the second number
    import numpy as np
    n = 120; c = np.cos((np.arange(n)+.5)*np.pi/n); g = (c[:, None, None]+c[None, :, None]+c[None, None, :])/3; I = (np.maximum(g, 0)*np.sqrt((1+g)/(1-g))).mean()
    return 1/12, .5*(1/6)**.5*1.5**.5*I, .5*(1/6)**.5*I
if __name__ == '__main__':
    print('one site per block, lambda -> 0: correlation of neighbours >= %.4f, infrared term %.4f (bare operator), %.4f (dressed operator)' % one_site_blocks())
    print('graph: degree %(deg)d = %(t)d+%(l)d, within distance two %(far)d, blocks near a bond %(blocks)d, common neighbours %(common)s' % G6)
    print('integrals %.7f %.7f %.7f %.7f %.9f, Watson %.12f' % tuple(float(mp.mpf(z.mid.a)) for z in (J_v, J_p, J_pp, J_m, J_w, WA)))
    fr = lambda z: Fr(*z) if isinstance(z, list) else Fr(z); bad = 0; cases = json.load(open(sys.argv[1])); names = dict(V='V', Uo='u', TJ='TJ', l='l', al='alpha', th='th', a='share')
    for x in cases:
        kw = {names[k]: fr(z) for k, z in x.items() if k in names}
        try: o = evaluate(x['model'], fr(x['lam']), fr(x['r']), riem=bool(x.get('full')), **kw); F, amp = lo(o['F']), lo(o['amp']); txt = 'F>=%.5f amplitude>=%.5f' % (F, amp)
        except No as z: o = None; txt = str(z)
        if x.get('expect') == 'refuse': ok = o is None or F <= 0 or amp <= 0; print('%-46s refused: %s (%s)' % (x['name'], ok, txt))
        else: ok = o is not None and F >= x['F'] and amp >= x['amp'] and F > 0 and amp > 0; print('%-46s %s printed: F>=%s amplitude>=%s %s' % (x['name'], txt, x['F'], x['amp'], 'OK' if ok else 'NOT OK'))
        bad += not ok
        if x.get('full') and o: print('    '+'  '.join('%s=%.6g' % (k, float(mp.mpf(z.mid.a))) for k, z in o.items()))
    print('RESULT chain_interval %s, %d cases, max MB %d' % ('OK' if not bad else 'FAILED', len(cases), resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)); sys.exit(bad > 0)
