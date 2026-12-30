"""Every constant of Theorem 1, with outward rounding (python-flint balls; time integrals are cell suprema times cell length).
Units: Hartree atomic units; lambda = amplitude of the vector potential. Notation of Section 4 of the paper.   usage: a3_constants.py [number of time cells]"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard()
import bisect
from math import comb
from flint import arb, acb, acb_series, ctx
ctx.prec = 90
K = int(sys.argv[1]) if len(sys.argv) > 1 else 12000
pi = arb.pi(); T = arb('107.011'); w = arb(2); n = 30; Ec = arb('1.5'); Em, Ep = arb('0.9'), arb('2.1'); half = arb(1)/2; cpi = acb(pi)
UP = lambda x: arb(x.upper()); LO = lambda x: arb(x.lower())
mx = lambda x, y: x if x.upper() >= y.upper() else y
mn = lambda x, y: x if x.upper() <= y.upper() else y
fl = lambda x: float(x.upper())
# --- first-order amplitude a(E)/lambda = v M (1/2)[g^(E-Ec) + g^(E-Ec+2w)], as a power series in E
fac = acb(arb.fac_ui(n))
def ghat(x):                                      # int g(t) e^{ixt} dt = T n! 2^-n / (Gamma(1+n/2+s) Gamma(1+n/2-s)), s = xT/2pi
    s = x*acb(T/(2*pi)); return (s+16).rgamma()*((-1)*s+16).rgamma()*(acb(T)*fac/acb(2)**n)
def amp(E, L=2):
    e = acb_series([E, 1], L); k = (2*e).sqrt()
    C1 = (2*cpi/k/(1-((-2*cpi)/k).exp())).sqrt()*(1+1/(k*k)).sqrt()/3
    M = (2/acb(3).sqrt())*(acb(2/pi)/k).sqrt()*6*C1*k*k/((1+k*k)*(1+k*k))*(((-2)/k)*k.atan()).exp()
    c = ((e-acb(Ec))*acb(pi/(Ep-Em))).cos(); v = c
    for _ in range(9): v = v*c
    return v*M*(ghat(e-acb(Ec))+ghat(e-acb(Ec)+acb(2*w)))*acb(half)
sq = lambda j: (lambda E, _: amp(E)[j]*amp(E)[j])
na = acb.integral(sq(0), acb(Em), acb(Ep), rel_tol=arb('1e-15')).real.sqrt(); nd = acb.integral(sq(1), acb(Em), acb(Ep), rel_tol=arb('1e-15')).real.sqrt()
print('norm_a=%.8f norm_da=%.7f' % (float(na), float(nd)), flush=True)
# --- |g^(j)| on the K cells of [-T/2, T/2], j <= 19
MD = 18; st = T/K; cf = [arb(comb(n, i))/arb(2)**n for i in range(n+1)]; nu = [(n-2*i)*pi/T for i in range(n+1)]
pw = [[cf[i]*nu[i]**j for i in range(n+1)] for j in range(MD+2)]; G = [[None]*K for _ in range(MD+2)]
for q in range(K):
    t = arb(-T/2+st*(q+half))+arb(0, (st/2).upper()); sc = [(nu[i]*t).sin_cos() for i in range(n//2)]
    for j in range(MD+2):
        r = j % 4; s = arb(0)
        for i in range(n//2): s += pw[j][i]*(sc[i][1] if r == 0 else -sc[i][0] if r == 1 else -sc[i][1] if r == 2 else sc[i][0])
        G[j][q] = UP(abs(2*s+(cf[15] if j == 0 else 0)))
def cum(f):                                       # upper bound of int^t f at the end of each cell
    o = []; s = arb(0)
    for x in f: s = UP(s+x*st); o.append(s)
    return o
CG = [cum(G[j]) for j in range(MD+2)]; P0 = 1/arb(3).sqrt()
# --- |u_+(t)|^2 <= (1/4) int dmu(E) min(int^t g, 2/|E-Ec|)^2, mu = spectral measure of p_z phi_0, mu(R) = 1/3
def M2(a, b):
    E = acb(arb((a+b)/2, ((b-a)/2).upper())); k = (2*E).sqrt(); q = 2*cpi/k
    return (acb(4)/3*acb(2/pi)/k*36*(q/(1-(-q).exp()))*(1+1/(k*k))/9*k**4/(1+k*k)**4*(-4/k*k.atan()).exp()).real
cells = []; low = arb(0); NE = 12000; ed = [arb('0.02')+(arb(12)-arb('0.02'))*i/NE for i in range(NE+1)]
for x, y in zip(ed[:-1], ed[1:]):
    m = M2(x, y); low += LO(m)*(y-x); d = abs(arb((x+y)/2)-Ec)-(y-x)/2; cells.append((LO(d) if d.lower() > 0 else arb(0), UP(m*(y-x))))
cells.append((Ec-arb('0.02'), UP(arb(1)/3-low)))  # bound states with l = 1 (E <= -1/8), 0 < E < 0.02 and E > 12: distance >= Ec - 0.02
cells.sort(key=lambda z: float(z[0])); ds = [float(c[0]) for c in cells]; A = [arb(0)]
for d, c in cells: A.append(A[-1]+c)
S = [arb(0)]*(len(cells)+1)
for i in range(len(cells)-1, -1, -1): S[i] = S[i+1]+(cells[i][1]*4/cells[i][0]**2 if ds[i] > 0 else arb(1e30))
def U(Gt): i = bisect.bisect_left(ds, 2/float(Gt)); return UP((A[i]*Gt*Gt+S[i]).sqrt()/2)
# --- (4.6): sup over 0 <= y <= u of c y + sqrt(max(0, (c^2+2E) y^2 + 2 y h))
def mom(u, h, E, c):
    q = c*c+2*E
    if q.lower() >= 0: return UP(c*u+UP(q*u*u+2*u*h).sqrt())
    Q = -q; return UP(c*u+h/Q.sqrt()) if u.upper() >= (h/Q).lower() else UP(c*u+UP(mx(2*u*h-Q*u*u, arb(0))).sqrt())
s35 = (arb(3)/5).sqrt(); s74 = ((arb(3)/7)+((arb(2)/21)**2+arb(4)/45).sqrt()).sqrt(); E0 = -half; Er, Ea = E0+w, E0-w
um = [[UP(x*P0/2) for x in CG[j]] for j in range(MD+2)]; up = [[mn(U(x), UP(x*P0/2)) for x in CG[0]]]+um[1:]
h = lambda j, q: UP(um[j+1][q]+G[j][q]*P0/2); gap = -arb(1)/8-Ea
pp = [[UP(s35*mom(up[j][q], h(j, q), Er, half)) for q in range(K)] for j in range(MD+1)]
pm = [[UP(s35*mom(mn(um[j][q], UP(h(j, q)/gap)), h(j, q), Ea, half)) for q in range(K)] for j in range(MD+1)]
m = MD; I = [sum((comb(m, j)*sum((G[m-j][q]*p[j][q] for q in range(K)), arb(0))*st for j in range(m+1)), arb(0))/2 for p in (pp, pm)]
d2, d0, dm = E0+2*w-Ep, Em-E0, Em-E0+2*w; eps2 = UP(I[0]*(d2**-m+d0**-m)+I[1]*(d0**-m+dm**-m))
tot = [arb(0)]*K
for p, Ek in ((pp, E0+2*w), (pp, E0), (pm, E0), (pm, E0-2*w)):
    y = [UP(x/2) for x in cum([G[0][q]*p[0][q] for q in range(K)])]; dy = [UP(x/2) for x in cum([G[1][q]*p[0][q]+G[0][q]*p[1][q] for q in range(K)])]
    for q in range(K):
        hh = UP(dy[q]+G[0][q]*p[0][q]/2); yy = mn(y[q], UP(hh/(E0-Ek))) if (E0-Ek).lower() > 0 else y[q]; tot[q] = tot[q]+UP(s74*mom(yy, hh, Ek, arb(1)))
c3 = arb(0)
for q in range(K): c3 += G[0][q]*UP(abs((w*(arb(-T/2+st*(q+half))+arb(0, (st/2).upper()))).cos()))*tot[q]*st
c3 = UP(c3); print('eps2=%.4e c3=%.2f cells=%d' % (fl(eps2), fl(c3), K), flush=True)
# --- tails at R (Lemma 4.2 with m = 10, kappa = 0.004); every term falls when R grows
a0 = arb('5.29177210903e-11'); AS = arb('24.188843265857'); kp, km = (2*Ep).sqrt(), (2*Em).sqrt(); wd = arb('1.02')/km-arb('0.98')/kp; J = Ep-Em
mt = 10; kap = arb('0.004'); sup = arb(0); NC = 1500; sig = arb(0); half_i = acb(0, 1)
for i in range(NC):                               # complex kappa-neighbourhood of J
    z = acb(arb(Em-kap+(J+2*kap)*(i+half)/NC)+arb(0, ((J+2*kap)/(2*NC)).upper()), arb(0, kap.upper())); k = (2*z).sqrt()
    sup = mx(sup, UP(abs(amp(z, 1)[0]))); sig = mx(sig, UP(abs(((2-half_i/k).digamma()+(2+half_i/k).digamma())/(2*k**3))))
kmin, kmax = (2*(Em-kap)).sqrt(), (2*(Ep+kap)).sqrt(); cb = arb(0)
for i in range(400):                              # rectangle [0.8,2.2] x [-0.1,0.1]: |b-1| <= cb/r, |b_r| <= cb/r^2 for r >= 1
    for s in range(-8, 8):
        z = acb(arb('0.8')+(arb('1.4')*(i+half))/400+arb(0, arb('0.00176').upper()), (arb(s)+half)/80+arb(0, arb('0.00626').upper())); k = (2*z).sqrt(); et = -1/k; ei = UP(abs(et.imag)); ca = LO(arb(mn(abs((k/abs(k)).real), arb(1)).lower()))
        gm = LO(abs((2+half_i*et).gamma()))
        cb = mx(cb, UP(abs(1-half_i*et)*(3+ei).gamma()*(1-ei/(2*abs(k)))**(-(3+ei))*ca**(-ei)/(2*abs(k)*gm)))
B = UP(1+cb)                                      # |b| for r >= 1
F0 = UP(sup*(2/(pi*kmin)).sqrt()*B/2); F1 = UP(F0*(kmax+1/kmin+cb)); fm = arb.fac_ui(mt)
LB = lambda F, d: J*F*fm*(2/(d*kap))**mt
def tails(R):
    t1 = arb('0.98')*R/kp; t2 = arb('1.02')*R/km; lg = ((2*kmax*R).log()+1)/kmin**3+sig
    D2 = t2-R/kmin-lg; D1 = R*(1/kp-kap/kmin**3)-lg-t1; assert D2.lower() > 0 and D1.lower() > 0
    e1 = t2*(R.sqrt()*2*LB(F0, D2)+LB(sup*200, t2)); e2 = t1*2*LB(F0, D1)*(R/(2*mt-1)).sqrt()
    T2 = R/kmin+lg; T1 = D1+t1; c = lambda F: J*F*fm*(2/kap)**mt
    out = lambda F: c(F)*(D2**(2-mt)/(mt-2)+T2*D2**(1-mt)/(mt-1)+D1**(2-mt)/(mt-2)+T1*D1**(1-mt)/(mt-1)); ins = lambda F: t2*t2*LB(F, t1)
    m0 = (2/(pi*km)).sqrt()*(1+cb/R); m1 = m0*(kp+1); e3 = J.sqrt()/2*(m0*(out(F1)+ins(F1))+m1*(out(F0)+ins(F0)))
    x = cb/R; dev = 10*x/(1-x)+(1/(2*km))*((1+x)**2*(1/(km**3*R)+20*x/(R*(1-x)))+x*(2+x)/km); e4 = na*dev
    Dm = R*arb('0.97')/kp; osc = (2*na*nd/(4*Em)+na**2/(4*Em**2))/(2*Dm)+na**2/(4*Em)*(arb('1.1')*R/km**3)/(2*Dm**2)
    return UP(e1+e2+e3+e4), UP(e1+e2+e3), UP(osc)
R0 = arb('0.01')/a0; D, D3, osc = tails(R0)
print('tails at 1 cm: delta/lambda=%.2e of which oscillating parts=%.1e, <a,osc a>/lambda^2=%.1e ; sup|a|=%.3f cb=%.3f |sigma\'|<=%.3f' % (fl(D), fl(D3), fl(osc), fl(sup), fl(cb), fl(sig)))
# --- the right side of (1.5), in attoseconds; x = (I / 10^8 W/cm^2)^(1/2)
lam0 = (arb('1e8')/arb('3.50944758e16')).sqrt()/w
def err(x, Rm):
    be = eps2*lam0*x+c3*(lam0*x)**2; den = (na-be)**2
    return AS*2*be*(nd+na/(4*Em)+D)/den, AS*arb(Rm)/a0*wd*be**2/den, AS*(na*D+osc)/den
for I8, Rm in ((1, '0.01'), (1, '0.1'), (1, '1'), (10, '0.01'), (10, '0.1'), (10, '1')):
    a, b, c = err(arb(I8).sqrt(), Rm); print('bound I8=%g R=%s line=%.3e window=%.3e rest=%.1e sum=%.4e' % (I8, Rm, fl(a), fl(b), fl(c), fl(a+b+c)))
def holds(cw, N=4000):                            # is the sum <= 0.0002 x^2 + cw x^4 R + 0.0001 for all 0 <= x <= sqrt(10) and 1 cm <= R <= 1 m ? (the sum is linear in R)
    X = arb(10).sqrt()/N; bad = 0
    for i in range(N):
        x = arb(X*(i+half))+arb(0, (X/2).upper()); lo = LO(X*i)
        for Rm in ('0.01', '1'): bad += not (sum(err(x, Rm)).upper() <= (arb('0.0002')*lo**2+arb(cw)*lo**4*arb(Rm)+arb('0.0001')).lower())
    return bad
print('inequality (1.5): cells that fail=%d' % holds('0.015')); print('control, 0.014 in place of 0.015: cells that fail=%d' % holds('0.014'))
print('RESULT a3 done, %.0f MB' % check(290))
