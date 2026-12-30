# Program 1: every constant of the paper in interval arithmetic (mpmath iv, 30 digits, outward rounding). Upper bounds; the slope is a lower bound.
# Letters: rb = r_b, sg = sigma, vp = v_perp, ell = l, Lam = Lambda, one = factor in H(i,j), Qx = Q^2/4, izend = i_z, lev = Tt = T_*, kth = kappa, ep = e (one-zone moment), cs = c, cs1 = 911.
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss
guard()
from math import factorial, comb
from mpmath import iv, mp
iv.dps = 30; I = iv.mpf; pi = iv.pi; sq = iv.sqrt; up = lambda x: float(mp.mpf(x.b))*(1+1e-15); lo = lambda x: float(mp.mpf(x.a))*(1-1e-15)
def hull(a, b): return I([I(a).a, I(b).b])
hb = I('1.054571817e-34')*hull('0.999999999', '1.000000001'); c0 = I(299792458); w0 = 2*pi*I('1420405751.768')
mue, mun = I('9.2847646917e-24'), I('1.41060679545e-26'); p, m = (mue+mun)/hb, (mue-mun)/hb      # rad/(s T)
M = I('1.6735328e-27')*hull('0.999999', '1.000001'); hM = hb/M; k = w0/c0
# atomic units with the reduced mass
a0 = I('5.29465409e-11'); qe = I('1.602176634e-19'); mr = I('9.10442521e-31'); v0 = hb/(mr*a0); t0 = mr*a0**2/hb; Bau = hb/(qe*a0**2); Eau = hb**2/(mr*a0**3*qe); Mt = M/mr
Mo = lambda j: I(factorial(j+2))/I(2)**(j+1); nu = lambda j: sq(Mo(2*j))                             # <u,r^j u>, ||r^j u||
def smooth(nf):                                                                                  # Lemma 4.1: n_k, m_k of S_0 f from ||r^k f||
    S0 = I(8)/3; ft = [nf[0]]+[nf[j]+nu(j)*nf[0] for j in (1, 2, 3)]; n = [S0*nf[0]]; q = [n[0]+sq(2*n[0]*ft[0])]
    for j in (1, 2, 3):
        rhs = ft[j]+(3*q[0] if j == 1 else I(j*(j+1))/2*n[j-2]+j*q[j-1]); n.append(S0*rhs+nu(j)*n[0]); q.append(n[j]+sq(2*n[j]*rhs)+j*n[j-1])
    return n, q
def odd2(j): r = 1; [r := r*i for i in range(1, 2*j, 2)]; return I(r)
class Zone:
    """bounds of the field of one zone (b_1 = 1), tube of radius r; kinds: 'L1' int dz, 'L2' (int dz)^(1/2), 'sup', 'mom' int |z| dz"""
    def __init__(s, w, r): s.w, s.r = I(w), I(r)
    def N(s, j, kind):
        w = s.w
        if kind == 'L1': return [sq(2*pi)*w, I(2), 4*iv.exp(-I(1)/2)/w, 2*(1+4*iv.exp(-I(3)/2))/w**2][j] if j < 4 else sq(2*pi*factorial(j))*w**(1-j)
        if kind == 'L2': return sq(sq(pi)*w*odd2(j)/I(2)**j)*w**(-j)
        if kind == 'sup': return [I(1), iv.exp(-I(1)/2)/w][j] if j < 2 else I('1.0865')*sq(I(factorial(j)))*w**(-j)
        if kind == 'mom': return 2*w**2 if j == 0 else sq(2*pi*factorial(j))*w**(2-j)
    def D(s, n, j, kind): return sum((comb(n, l)*k**(2*(n-l))*s.N(j+2*l, kind) for l in range(n+1)), I(0))     # |D^n b^(j)|, D = d^2+k^2
    def series(s, i, j, kind, comp, start=0):
        t = I(0); last = None
        for n in range(start, 14):
            if comp == 'z': 
                if 2*n < i: continue
                x = I(factorial(2*n)//factorial(2*n-i))*s.r**(2*n-i)/(I(4)**n*factorial(n)**2)*s.D(n, j, kind)
            else:
                if 2*n+1 < i: continue
                x = I(factorial(2*n+1)//factorial(2*n+1-i))*s.r**(2*n+1-i)/(2*I(4)**n*factorial(n)*factorial(n+1))*s.D(n, j+(comp == 'p'), kind)
            t += x; last, prev = x, last
        assert up(last) < 0.2*lo(prev); return t+last                                              # remainder of the series <= last term (ratio < 1/5)
    def M(s, i, j, kind='L1'): return s.series(i, j, kind, 'z')+s.series(i, j, kind, 'p')           # |d_perp^i d_z^j B_1| <= |..B_z| + |..(B_x+iB_y)|
def clock(P, verbose=True):
    g = {q: I(x) for q, x in P.items()}; v, w, L, B0, bz, bp, ell, rb, sg, vp = [g[q] for q in ('v', 'w', 'L', 'B0', 'bz', 'bp', 'ell', 'rb', 'sigma', 'vperp')]
    r = rb+20*sg; Z = Zone(P['w'], r); b1 = (pi/2)*I(P['v0'])/(sq(2*pi)*w*p); D0 = 6*w; T = L/v; Tt = (L+2*D0)/v; Dl = pi/2*I(P['v0'])/L; dm = I(P.get('dmax', '1.1'))*Dl+4*p**2*B0**2/w0
    be = sq(bz**2+bp**2); vt = v+vp; O = {}
    # sup norms, rates
    bh = b1*Z.M(0, 0, 'sup'); fh = p*bh; Fs = p*(B0+be); Lam = I(1)/ell
    for n in range(1, 5):
        for i in range(n+1): x = (Z.M(i, n-i, 'sup')/Z.M(0, 0, 'sup')); Lam = x**(I(1)/n) if x**(I(1)/n) > Lam or up(x**(I(1)/n)) > up(Lam) else Lam
    eps2 = 8*p*(B0+be+bh)/w0*(p/m)*I('1.00001'); assert up(eps2) < 1e-3; one = 1+eps2+I('1e-4')         # H_2 and tails beyond 6 w
    H = lambda i, j: one*p*b1/(2*v)*Z.M(i, j)                                                       # per zone: int |d_perp^i d_z^j H| dt
    st = lambda n, t: one*m*be*t/ell**n                                                             # static part
    ip, iz = H(1, 0), H(0, 1); j0 = p*b1/(2*v)*Z.M(0, 0)
    lap2 = 4*p**2/w0*((B0+be+bh)*k**2*bh+3*(2*(bh*Lam)**2+2*(be/ell)**2))*Tt*I('1.00001')
    LapH = lambda n: one*n*k**2*j0+lap2
    tA, tB = L/v, 2*D0/v
    # Step 3: motion
    def I1(a, n, t): return n*(ip if a < 2 else iz)+st(1, t)
    LapU = lambda n, t: LapH(n)+sum((I1(a, n, t)**2 for a in range(3)), I(0))
    O['recoil'] = hM/2*(LapU(1, Tt)*tA+LapU(2, Tt)*tB)
    tau = hM/(2*sg); th = hM*Tt/(2*sg**2); s1 = sq(1+th**2); I2 = 2*max([H(2, 0), H(1, 1), H(0, 2)], key=up)+st(2, Tt)+lap2; I3 = 2*max([H(3, 0), H(2, 1), H(1, 2), H(0, 3)], key=up)+2*st(3, Tt)+3*Lam*lap2
    Ia = [I1(a, 2, Tt) for a in range(3)]; sI = sum(Ia, I(0)); sI2 = sum((x**2 for x in Ia), I(0))
    O['second'] = Tt*(sq(I(3))*tau**2*Tt*(9*I2+2*sI**2)+hM/2*tau*Tt*(9*I3+3*I2*sI*3+sI*sI2))
    # Weyl term, z: endpoint identity
    izend = (dm+m*bp+2*p*b1*I('1e-7')+8*p**2*(B0+be)*be/w0+vp*(2*ip+st(1, Tt)))/v; lev = (L+2*D0)/v; Jp, Jz = ip*lev+st(1, Tt)*Tt, iz*lev+st(1, Tt)*Tt
    O['weyl'] = hM*s1*(4*I1(0, 2, Tt)*Jp+izend*Jz+I1(2, 2, Tt)*Jz+(k**2*j0+lap2)*lev)
    O['third'] = (tau*(2*Jp+Jz))**2
    # Step 2: oscillating terms
    def Gr(f, t):
        g1 = (Fs+I('1.25')*f)/w0; X = dm+2*Fs+f; Vh = Fs+I('1.5')*f; g2 = pi/(2*w0)*I('1.00001')*(vt*Lam*(p*be+I('1.25')*f)/w0+g1*(X+Vh)); H2 = 2*(Fs+f)**2/w0
        res = 3*vt*Lam*g2+g2*(X+Vh+H2)+g1*H2+(3*Lam*g2+Lam*(p*be+I('1.25')*f)/w0)*3*(tau*2+hM*sI)+hM/2*3*(3*Lam)**2*(g2+(p*be+I('1.25')*f)/w0)
        return g1, g2, res*t*I('1.00002')
    g1d, g2d, rd = Gr(fh*I('1e-4'), Tt); g1z, g2z, rz = Gr(fh, 4*D0/v); O['osc'] = rd+rz
    al = p*B0/w0; O['ends'] = al**3*2+al**2/2*I('1.01')+al*dm/w0*2+p*be/w0+I('1.25')*fh*I('1e-7')/w0+g2d
    # Step 1: atom (atomic units)
    a2, a2d = Z.series(0, 0, 'L2', 'A'), Z.series(0, 1, 'L2', 'A'); E2 = (w0*b1/Eau)**2*(a2**2+4*20*sg*a2*a2d)/v/t0*2;   # int of the supremum over the packet: int|f| + 2h int|f'|
    Es = w0*b1*Z.series(0, 0, 'sup', 'A')/Eau; V1 = vt*I('1.001')/v0; bs = (B0+be+bh)/Bau; b_1 = 2*(be/ell+bh*Lam)*a0/Bau; b_2 = 3*(be/ell**2+bh*Lam**2)*a0**2/Bau
    dEz = w0*b1*Z.series(0, 1, 'sup', 'A')*a0/Eau; dEp = 2*w0*b1*Z.series(1, 0, 'sup', 'A')*a0/Eau; e2 = w0*b1*(4*Z.series(2, 0, 'sup', 'A')+4*Z.series(1, 1, 'sup', 'A')+Z.series(0, 2, 'sup', 'A'))*a0**2/Eau; TT, TZ = Tt/t0, 4*D0/v/t0; ka = k*a0; wa = w0*t0; mom = V1*bs
    cs = cs1 = I(0); zeta = sq(Mo(2)+Mo(3)+Mo(4)/4)                                               # (sum_i ||zeta_i||^2)^(1/2)
    for j in range(4):                                                                             # sources r^j u, one and two factors S_0
        n1, q1 = smooth([nu(i+j) for i in range(4)]); n2, q2 = smooth(n1[:4]); cs = max([cs]+n1+q1+n2+q2, key=up)
        if j == 1: cs1 = max([n1[0], n1[1], q1[0], q1[1], n2[0], n2[1], q2[0], q2[1]], key=up)
    nz = [sq(Mo(2*i+2)+Mo(2*i+3)+Mo(2*i+4)/4) for i in range(4)]; c6 = smooth(nz)[0][1]             # || |r| S_0 (r_i(1+r/2)u) ||
    A = {}; S1 = Es*TZ+mom*TT; small = dEp+dEz+e2+b_1+b_2+bs**2
    A['mean'] = 10*(b_1*V1+b_2+bs*b_1+bs**2+e2)*TT                                             # item (1) of the list in Section 4
    A['polar'] = (sq(I(180))+wa*c6)*I('1.0001')*(E2+2*Es*mom*TZ+mom**2*TT)
    A['WL'] = zeta*(1+I(8)/3*wa)/2*bs*S1
    A['drift'] = zeta*(1+I(8)/3*wa)*(vt*I('1.001')/v0*dEz*TZ+(2*vp+4*tau+4*hM*sI)/v0*dEp*TZ+ka**2*S1/(2*Mt)+b_1*V1**2*TT+bs*b_1*TT/Mt)
    A['time'] = I(8)/3*zeta*wa**2*S1
    A['spin'] = 2*wa*(1+wa)*I('0.52')*b_1*cs1*TT
    A['rest'] = 20*cs*((Es+mom+bs+small)*small+V1*(b_2+e2+bs*b_1)+(bs+small)*b_2+wa*(b_2+V1*b_1)+4*wa**2*small)*TT
    O['atom'] = sum(A.values(), I(0)); O['atomend'] = zeta*(Es*I('1e-5')+mom)*(1+I(8)/3*wa)+2*cs*small
    # pathwise terms (Step 5)
    sgt = sg*s1; rho2 = rb**2+2*rb*sgt*sq(pi/2)+2*sgt**2; Rk = p*b1/(2*v)*Z.series(0, 0, 'L1', 'p')/r        # Q_k <= Rk rho (series is increasing in rho)
    qs = m*bp*Tt; Qx = (Rk*sq(rho2)+qs/2)**2*I('1.001'); Q = 2*sq(Qx); n0 = p**2*B0**2/w0
    O['BS'] = p**2/(8*w0)*b1**2*Z.M(0, 0, 'L2')**2/v*2*I('1.00001')
    O['static'] = p**2/w0*(2*B0*bz+be**2)*Tt+p*m/w0*bp*b1*Z.series(0, 0, 'L1', 'p')/v*2+2*n0*dm/w0*Tt
    oo = m/w0*(B0+bz)*2*Rk*sq(rho2)+p**2/w0*(B0+bz)*bp*Tt+m/w0*bp*2*j0*2+O['BS']*2
    O['perp'] = 2*n0*Tt*Qx+2*p**2/w0*bp**2*Tt+2*Q*oo
    eta = O['recoil']+O['second']+O['osc']+O['ends']+O['atom']+O['atomend']; O['eta'] = eta*I('1.001')
    eP = 2*O['eta']+O['eta']**2+I('2.001')*(O['ends']+O['atomend'])+O['weyl']+O['third']+O['BS']+O['static']+O['perp']
    # slope (Step 6)
    kth = Z.series(0, 0, 'L1', 'z', 1)/Z.N(0, 'L1')+I('1e-6'); th0 = p*b1*Z.N(0, 'L1')/v; sn = min(iv.sin(th0*(1-kth)), iv.sin(th0*(1+kth)), key=lo)
    ep = p*b1/(2*v**2)*Z.series(0, 0, 'mom', 'z')*2
    x1, x2 = iv.sin(I('0.9')*Dl*T), iv.sin(I('1.1')*Dl*T); sd = min(x1, x2, key=lo)
    slope = T/2*sn**2*sd-ep*(1+dm*T)-Tt*Qx*4                                              # (7.6) of the paper
    x = eP/slope; fr = Dl*ep+kth*th0+4*Qx+eP; fr0 = kth*th0+4*Qx+eP
    O.update(eP=eP, slopeT=slope/T, x=x, rel=x/w0, fringe=fr, fringe0=fr0, theta=th0, Z=2*n0, Q2=4*Qx, Lam=Lam)
    if verbose:
        print('  one-off numbers: b1 %.4g T, tube %.3g m, Lambda %.4g /m, iz %.4g ip %.4g /m, izend %.3g /m, cs %.3g cs1 %.3g c6 %.3g, E max %.3g V/m, atom parts %s' % (up(b1), up(r), up(Lam), up(iz), up(ip), up(izend), up(cs), up(cs1), up(c6), up(Es*Eau), {q: '%.1e' % up(x) for q, x in A.items()}))
    return O
def table(P, vs, verbose=True):
    worst = {}
    for i, (a, b) in enumerate(zip(vs[:-1], vs[1:])):
        o = clock(dict(P, v=hull(a, b)), verbose and i == 0)
        for q, x in o.items(): worst[q] = max(worst.get(q, 0), up(x)) if q not in ('slopeT',) else min(worst.get(q, 9), lo(x))
    return worst
BASE = dict(v0='1000', w='0.025', L='1', B0='0.2e-6', bz='1e-9', bp='0.1e-9', ell='0.05', rb='1e-3', sigma='1e-4', vperp='1')
if __name__ == '__main__':
    vs = [900+5*i for i in range(41)]
    R = (('A  0.9 to 1.1 km/s, 1 m, 0.2 uT', {}), ('A1 one speed 1000 m/s', {'one': 1}), ('A2 perfect static field, one speed', dict(one=1, bz='0', bp='0')), ('A3 same as A, whole central fringe |delta| <= 2.2 Delta (only the fringe numbers count)', dict(dmax='2.2')),
         ('B  worse static field: 1 uT, 10 nT along, 1 nT across', dict(B0='1e-6', bz='1e-8', bp='1e-9')), ('C  L = 0.5 m', dict(L='0.5')), ('D  slow beam 270 to 330 m/s', dict(v0='300', vperp='0.3', slow=1)), ('E  wide beam, radius 3 mm', dict(rb='3e-3')))
    for name, ch in R:
        P = dict(BASE, **{q: x for q, x in ch.items() if q not in ('one', 'slow')}); o = table(P, [1000, 1000] if 'one' in ch else [270+I(3)*i/2 for i in range(41)] if 'slow' in ch else vs, name[:2] == 'A ')
        print(name); print('   parts of eps_P: ' + ', '.join('%s %.2e' % (q, o[q]) for q in ('BS', 'static', 'perp', 'weyl', 'recoil', 'second', 'third', 'osc', 'ends', 'atom', 'atomend')))
        print('   eps_P <= %.3e, slope >= %.4f T, centre error <= %.3e rad/s = %.3e Hz = %.3e of w0; Z = %.5f rad/s = %.4e of w0; fringe error %.4f at half height, %.5f at the centre; theta <= %.4f, Q^2 <= %.2e' % (o['eP'], o['slopeT'], o['x'], o['x']/6.283185, o['rel'], o['Z'], o['Z']/up(w0), o['fringe'], o['fringe0'], o['theta'], o['Q2']))
    print('RESULT done')
