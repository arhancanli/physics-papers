# Program 1: every number of Theorems A and B in ball arithmetic (python-flint, 128 bits).
# Units: plain model |U|=2 (one unpaired electron costs 1); model with localised electrons t_p=1. J' = lambda^2 J_0.
# Notation as in the paper: Section 6 (energy), 7 (overlap), 8 (sum over wave vectors), 9 (changes for Theorem B).
import sys, json, resource
from flint import arb, fmpq, ctx
ctx.prec = 128
R = lambda a, b=1: arb(fmpq(a, b))
def num(x): return R(*x) if isinstance(x, tuple) else R(x) if isinstance(x, int) else x
def U(x): return arb(x.upper())
def least(*xs): return min((U(x) for x in xs), key=lambda z: float(z))
class Refused(Exception): pass
def need(cond, msg):
    if not bool(cond): raise Refused(msg)
# ---- lattice integrals: E[P(g)(1-g)^(-1/2)] and E[v/(1-g)], g = (cos q1+cos q2+cos q3)/3
W = arb(6).sqrt()/(32*arb.pi()**3)*R(1,24).gamma()*R(5,24).gamma()*R(7,24).gamma()*R(11,24).gamma()      # E[1/(1-g)], Watson
KM = 900; walks = [1, 6]
for n in range(2, KM+6):
    z = 2*(2*n-1)*(10*n*n-10*n+3)*walks[-1]-36*(n-1)*(2*n-1)*(2*n-3)*walks[-2]; assert z % n**3 == 0; walks.append(z//n**3)
mom = [R(walks[n], 36**n) for n in range(KM+6)]; tailW = W-sum(mom[:KM+1])
def Eroot(P):                      # upper bound; coefficients b_n of (1-g)^(-1/2) decrease, the rest is <= b_(2K+1) sum|P_j| (rest of Watson's series)
    s = arb(0); b = arb(1)
    for n in range(2*KM+1):
        for j, c in enumerate(P):
            if (n+j) % 2 == 0: s += b*c*mom[(n+j)//2]
        b = b*(2*n+1)/(2*n+2)
    return U(s+b*sum(abs(c) for c in P)*tailW)
def mul(P, Q):
    r = [arb(0)]*(len(P)+len(Q)-1)
    for i, x in enumerate(P):
        for j, y in enumerate(Q): r[i+j] += x*y
    return r
v = [R(3,16), R(1,2), R(3,8), R(0), R(-1,16)]; vn = sum(abs(c) for c in v)       # v = (1+g)^3(3-g)/16, sum of |coefficients| 9/8
I0 = Eroot(v); I1 = Eroot(mul(v, [R(1), R(1)])); I2 = Eroot(mul(v, [R(1), R(2), R(1)])); Im = Eroot(mul(v, [R(1), R(-2), R(1)]))
q_ = []; s_ = arb(0)
for c in [1-v[0]]+[-c for c in v[1:-1]]: s_ = s_+c; q_.append(s_)
IW = W-sum(q_[n]*mom[n//2] for n in range(0, len(q_), 2))
def trial(m, d):                   # rational vector of spin m/2, symmetric under S3 -> -S3; returns <S1>, <S3^2>
    import numpy as np
    S = m/2; k = np.arange(-S, S+.1); off = np.sqrt(S*(S+1)-k[:-1]*(k[:-1]+1))/2; X = np.diag(off, 1)+np.diag(off, -1); b = S
    for _ in range(200): c = np.abs(np.linalg.eigh(-6*b*X+d*np.diag(k*k))[1][:, 0]); b = c@X@c
    c = [int(round(1e12*(c[i]+c[m-i])/2)) for i in range(m+1)]; n = sum(x*x for x in c); kk = [fmpq(2*i-m, 2) for i in range(m+1)]
    s1 = sum(arb(c[i]*c[i+1])*arb(fmpq(m*(m+2), 4)-kk[i]*(kk[i]+1)).sqrt() for i in range(m))/arb(n)
    return s1, arb(sum(fmpq(c[i]*c[i], n)*kk[i]*kk[i] for i in range(m+1)))
def site(model, V, Uo):
    if model == 'A': return dict(w=arb(1), G=arb(1), Gp=arb(3), c=arb(1), s=arb(0), J0=arb(2), D=arb(1), hm=arb(2), glue=False)
    w = (1+V*V/4).sqrt(); G = w-1-Uo/2; need(G > 0, 'no pairing: Gamma <= 0'); Gp = G+2; c = (1+1/w)/2; s = (1-1/w)/2
    a1, a2, a3 = c*c/(2*G), 2*c*s/(G+Gp), s*s/(2*Gp); J0 = 4*(a1-a2+a3); D = (a1+a2+a3)/(a1-a2+a3); need(D >= 1, 'D<1')
    return dict(w=w, G=G, Gp=Gp, c=c, s=s, J0=J0, D=D, hm=J0*(1+D)/2, glue=True)
def chain(model, lam, r, V=0, Uo=0, TJ=0, l=1, al=(2,5), th=(3,4), a=(1,100), fro=None):
    """model 'A' or 'B'; r=(t/lambda)^2; TJ=T/J' (0: ground states); l in units 1/Gamma; al,th,a: free numbers of the energy lemma; fro=(h,C_*) frozen"""
    lam, r, V, Uo, TJ, l, al, th, a = map(num, (lam, r, V, Uo, TJ, l, al, th, a)); m = 5; S = R(5,2); st = site(model, V, Uo)
    w, G, Gp, c, s, J0, D, hm, glue = (st[k] for k in ('w', 'G', 'Gp', 'c', 's', 'J0', 'D', 'hm', 'glue')); hot = bool(TJ > 0)
    t = r.sqrt()*lam; J = J0*lam*lam; tau2 = 4*t*t+30*lam*lam; tau = tau2.sqrt(); tau1 = 4*t+30*lam; T = TJ*J
    a = a*G if hot else arb(0); tiny = arb('1e-40') if hot else arb(0); red = R(2303,10)*T; need(G-red > 0, 'T too large')
    ent = TJ*5*(2+(6 if glue else 2)*(-a/T).exp()).log() if hot else arb(0)
    # energies per block in units J'
    ein = r*(1+D)*R(25,8); con = 75*D/4; eex = 20+con; dd = r*(1+D)/2; Dc = dd-3*(D-1); Dr = dd-3*D; need(Dc >= 0 and Dr >= 0, 'D_r < 0: in-block hopping too small')
    s1, s33 = trial(5, float(dd.mid())); e1 = ein+con+3*s1*s1-dd*s33; nu = 12*e1*J/G; need(nu < 1, 'nu')
    cs = U(max(3*t+30*lam*al, 4*t+4*lam/al, key=lambda z: float(z.upper())))
    for z in (3*t+30*lam*al, 4*t+4*lam/al): assert z <= cs or z.overlaps(cs)
    def lemma(x):                  # x K + T >= - g0 sum(-h_b) - J' err p, coefficient x of K in units 1
        eps = cs+tau1*tau1/(x*G); need(x-(eps+tau1)/G > 0, 'energy lemma: theta too small'); g0 = 1/(x-eps/G); g1 = 1/(x-(eps+tau1)/G)-g0
        return g0, 5*tau2*(hm if glue else arb(1))*(33*(g0+g1)+123*g1)/J
    def small(p):
        q = p.sqrt(); q2 = lambda b: least(q, (b+2*tau*q)/(G-red/2)+tiny); pg = (2*tau*q/(2*w-red)+tiny)**2 if glue else arb(0)
        return q, q2, pg, (40*t*q2(t)+300*lam*q2(lam))*(2*pg).sqrt()/J
    p = U((2*tau/(G-red)+tiny)**2); g0, er = lemma(th)
    for _ in range(400):
        q, q2, pg, E3 = small(p); s3 = (1-5*(p+pg))/4; s3 = s3 if s3 > 0 else arb(0)
        K = (g0*(ein+eex-Dc*s3)+er*p+E3+ent-e1*(1-nu))/(1-th-a/G); need(K > 0, 'K'); pn = U(K*J/(5*G))
        if float(pn) >= float(p)*(1-1e-13): break
        p = pn
    q, q2, pg, E3 = small(p); s3 = (1-5*(p+pg))/4; need(s3 > 0, 's3'); K = 5*G*p/J
    g1_, er1 = lemma(1-a/G); rho = ((e1*(1-nu)-ent-er1*p-E3)/g1_-ein-con+Dr*s3)/6
    # words
    L = l/G; F = lambda x: (1-(-x*L).exp())/x; F1 = lambda x: (L-F(x))/x
    kap = 4*(c*c*F(2*G)-2*c*s*F(G+Gp)+s*s*F(2*Gp)); i0 = c*F(G)-s*F(Gp); iG = c*F(2*G)-s*F(G+Gp); ic = (c*F1(2*G)-s*F1(G+Gp))/2; r1 = 4*i0
    # double commutator: C_q/J' <= h K + g0(h) X(g) + rest
    xin = ein-Dc*s3; hfix = arb(((xin+eex*R(4,5))/K).sqrt().mid()) if fro is None else fro[0]; gh, eh = lemma(hfix); rest = hfix*K+eh*p+E3
    Cs = arb((rest+gh*(xin+eex*R(4,5))).mid()) if fro is None else fro[1]; pre = (J0/(6*kap)).sqrt()/4
    if glue: X = gh*(xin*I0+eex/2*I1+R(75,8)*(D-1)*Im)
    else: X = gh*(xin*I0+eex/4*I2)
    A = pre*(Cs.sqrt()*I0+(rest*I0+X)/Cs.sqrt()); j = lam*lam*kap; Tp = T/(1-2*L*T); AT = Tp/(6*j)*IW
    sup = 2*L*lam*lam*(5*r1)**2; om = (6*j*Cs*J).sqrt()
    ea = sup*(vn*(3*Tp+2*(Tp*Tp+om*om).sqrt())/(4*j*kap)+Tp/(j*kap)) if hot else sup*vn*2*om/(4*j*kap)
    fac = 2*vn if hot else vn; sO = S if hot else R(35,8).sqrt()
    Bs = 150*lam+20*t; cT = (150*lam*lam+40*t*t).sqrt()+(1+R(3,2).sqrt())*q*Bs
    y0 = (5*(20+40*p)).sqrt()
    if hot: need(4*R(35,8).sqrt()+10*pg.sqrt()+40*q <= y0, 'endpoint condition of step (c)')
    s10 = arb(10).sqrt(); pa = i0*s10*sO*((30*p).sqrt()+5*(2*pg).sqrt()); pb = (i0-iG)/G*s10*sO*5*arb(2).sqrt()*tau*(1+2*q); pc = ic*y0*cT
    pd = iG*(20*arb(2).sqrt()*S*q2(t)+20*S*(p+q2(t)*(2*pg).sqrt())); pe = iG*10*S*pg.sqrt(); parts = [x/kap for x in (pa, pb, pc, pd, pe)]; e = fac*sum(parts)
    Fv = rho-A-AT-e-ea; root = (Fv/2 if hot else Fv)*kap/(5*r1); dirct = Fv-(2 if hot else 1)*sum(parts)      # L^-3 M_0 >= F - (1 or 2) e as well
    if dirct > 0 and dirct.sqrt() > root: root = dirct.sqrt()
    amp = 2/w*root-10*pg.sqrt()
    return dict(F=Fv, amp=amp, rho=rho, A=A, AT=AT, e=e, parts=parts, ea=ea, p=p, pg=pg, nu=nu, kB=K, e1=e1, G=G, J0=J0, D=D, g0=g1_, err=er1*p, cs=cs/lam, h=hfix, Cs=Cs, T=T, TL=T/(lam*lam), s1=s1, s33=s33, kap=kap)
KEY = ('F', 'amp', 'rho', 'A', 'AT', 'e', 'parts', 'ea', 'p', 'pg', 'nu', 'kB', 'e1', 'G', 'J0', 'D', 'g0', 'err', 'cs', 'h', 'Cs', 's1', 's33', 'TL')
show = lambda o: '  '.join('%s=%s' % (k, '['+','.join('%.4g' % float(z) for z in o[k])+']' if isinstance(o[k], list) else '%.6g' % float(o[k])) for k in KEY)
def low(x): return float(x.lower())
if __name__ == '__main__':
    print('Watson', W.str(18), ' I0<=%.7f I1<=%.7f I2<=%.7f Im<=%.7f IW=%s' % (float(I0), float(I1), float(I2), float(Im), IW.str(12)))
    cases = json.load(open(sys.argv[1])); bad = 0
    for x in cases:
        tup = lambda z: tuple(z) if isinstance(z, list) else z
        kw = {k: tup(z) for k, z in x.items() if k in ('V', 'Uo', 'TJ', 'l', 'al', 'th', 'a')}; lam = tup(x['lam']); f = lambda **o: chain(x['model'], **{**dict(lam=lam, r=tup(x['r'])), **kw, **o})
        if x.get('expect') == 'refuse':
            try: o = f(); ok = not (o['F'] > 0 and o['amp'] > 0); why = 'F>=%.4f amplitude>=%.4f' % (low(o['F']), low(o['amp']))
            except Refused as z: ok = True; why = str(z)
            print('%-46s refused: %s (%s)' % (x['name'], ok, why)); bad += not ok; continue
        try: o = f()
        except Refused as z: print('%-46s NOT OK: refused (%s)' % (x['name'], z)); bad += 1; continue
        ok = bool(o['F'] > 0 and o['amp'] > 0); fro = (o['h'], o['Cs']); mono = []; prev = o
        for d in (2, 10, 1000):    # same free numbers, smaller lambda and T: every error term must fall
            n = f(lam=(lam[0], lam[1]*d), fro=fro); mono.append('%.4f' % low(n['F'])); ok = ok and all(float(n[k]) <= float(prev[k])*(1+1e-12) for k in ('A', 'e', 'ea', 'nu', 'kB', 'err', 'g0')) and bool(n['F'] > prev['F']); prev = n
        ok = ok and low(o['F']) >= x['F'] and low(o['amp']) >= x['amp']; bad += not ok
        print('%-46s F>=%.5f amplitude>=%.5f printed: F>=%s amplitude>=%s %s | lambda/2,/10,/1000: %s' % (x['name'], low(o['F']), low(o['amp']), x['F'], x['amp'], 'OK' if ok else 'NOT OK', ' '.join(mono)))
        if x.get('full'): print('    '+show(o))
    print('RESULT chain_ball %s, %d cases, max MB %d' % ('OK' if not bad else 'FAILED', len(cases), resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)); sys.exit(bad > 0)
