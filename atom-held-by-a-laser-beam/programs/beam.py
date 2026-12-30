# Program 1, part 2: the numbers of Theorem 2 (Sections 5 and 6 of the paper).  Beam of a Huygens source at a complex point, an exact solution of Maxwell's equations.
# mpmath interval arithmetic; the field outside the region Omega by monotone corner bounds on boxes.
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard
from mpmath import iv
import bound
iv.dps = 25
q = iv.mpf; pi = iv.pi; up = lambda x: float(x.b)*(1+1e-15); lo = lambda x: float(x.a)*(1-1e-15)
RAT = q(bound.RATIO); MR = RAT/(RAT+1); MT = (RAT+1)**2/RAT                  # m_r/m_e and M/m_r
WEIGHTS = ('0.2454', '0.2071', '0.1598', '0.1130', '0.0775', '0.0616', '0.0518', '0.0443')     # b_1..b_8 of Theorem 2
A0 = q('5.29177210544e-11')/MR; EK = q('315775.02480')*MR; TA = q('2.4188843265864e-17')/MR; EF = q('5.14220674763e11')*MR**2; Z0 = q('376.730313412')
def alpha_iv(om, nmax=25):
    s = q(0)
    for sg in (1, -1):
        ka = iv.sqrt(1-2*sg*om); p = 1+ka; x = (1-ka)/p; ax = max(abs(float(x.a)), abs(float(x.b)))
        for n in range(nmax):
            c = q((n+1)*(n+2)*(n+3)); I = c/p**5*((n+4)*x**n-(n*x**(n-1) if n else 0)); s += q(4)/3*I*I/((ka*(n+2)-1)*c)*(2*ka)**4
        # tail: the terms are <= (4/3) c (2n+4)^2 ax^(2n-2)/(..) ; ratio of consecutive terms <= 4 ax^2
        n = nmax; T = q(4)/3*q((n+1)*(n+2)*(n+3))*q(2*n+4)**2*q(ax)**(2*n-2)*16*q('1.2')**4; s += T/(1-4*q(ax)**2)*q([0, 1])
    return s
def mom(s):        # J[j] = int_0^2 (2-y)^j e^{-sy} dy
    E = iv.exp(-2*s); J = [(1-E)/s]
    for j in range(1, 8): J.append((q(2)**j-j*J[-1])/s)
    return J
def poly(J, c):    # int of polynomial in C = cos(theta), written in u = 1+C = 2-y
    return sum((a*J[i] for i, a in enumerate(c)), q(0))
def beam(lam_nm, w_um, P):
    lam = q(lam_nm)*q('1e-9'); kSI = 2*pi/lam; w = q(w_um)*q('1e-6'); s = (kSI*w)**2/2; b = s/kSI
    J = mom(s); J2 = mom(2*s); N2 = P*2*Z0*kSI**2/((2*pi)**3*J2[2]); N = iv.sqrt(N2)          # P = (1/2Z0)(2pi/k)^2 N^2 2pi J2[2]
    E0 = pi*N*J[2]; c2 = 2*pi*N                                               # E0 = pi N int u^2 ; |a| = N u e^{-sy}
    F = c2*J[1]; Fc = c2*poly(J, [0, -1, 1]); Fcc = c2*poly(J, [0, 1, -2, 1]); Fss = F-Fcc; Fc3 = c2*poly(J, [0, -1, 3, -3, 1])
    def Ff(c):       # F_f for f = sum c_j C^j
        a = [q(0)]*(len(c)+1)
        for j, x in enumerate(c):
            for i in range(j+1): a[i+1] += q(x)*math.comb(j, i)*(-1)**(j-i)
        return c2*poly(J, a)
    hx, hy, hz = Ff([1, 3, -1, -3])/8, Ff([3, 1, -3, -1])/8, Ff([0, 0, 1, 1])/2                # int eps_x n_j^2
    # sup |E(R)| <= E0 + 2 F_minus, F_minus = int over C < 1/2 of |a| (Lemma 6.1)
    Fm = c2*q('1.5')*iv.exp(-s/2)/s
    return dict(k=kSI, s=s, b=b, E0=E0/EF, F=F/EF, Fc=Fc/EF, Fcc=Fcc/EF, Fc3=Fc3/EF, Fss=Fss/EF, Fm=Fm/EF, hx=hx/EF, hy=hy/EF, hz=hz/EF, N=N, om=45.5633526)
def outside(s, sig1, eta1, grid=4000):   # sup of |E|/E0 outside Omega = {sigma <= sig1 b, |eta| >= eta1}; lengths in units of b, k = s
    s = up(s); EN = math.exp(-s)*4*math.pi/ (math.pi*(4/s-4/s**2+2/s**3-2/s**3*math.exp(-2*s)))*(1+1e-9)     # E0 = pi N J2, J2 = 4/s-4/s^2+2(1-e^{-2s})/s^3
    def g(sa, sb, ea, eb):
        C = math.cosh(s*eb); zt = s*math.sqrt(sa*sa+ea*ea); rho = math.sqrt((sb*sb+1)*(1-ea*ea)); Zz = math.sqrt(sb*sb*eb*eb+1)
        inv = 1/zt if zt > 0 else 1e9
        j0 = min(1, inv); j1 = min(1/3, (1+inv)*inv**2); j2 = min(1/15, inv**3*(1+3*inv+3*inv**2))
        return EN*C*math.sqrt((j0+j1+s*s*rho*rho*j2+s*Zz*j1)**2+(s*s*rho*rho*j2/2)**2+(s*s*rho*Zz*j2+s*rho*j1)**2)      # x, y, z components
    best = 0; n = grid
    S = [0.0]; 
    while S[-1] < 60: S.append(S[-1]+max(S[-1], .2)/250)
    for i in range(len(S)-1):                      # part eta <= eta1, all sigma
        for j in range(200): best = max(best, g(S[i], S[i+1], eta1*j/200, eta1*(j+1)/200))
    for j in range(n):                             # part sigma >= sig1, eta >= eta1
        sa = sig1
        for i in range(500 if j % 40 == 0 else 0):         # 1.01^500 > 60: the boxes reach the last estimate also for sig1 = 1
            sb = sa*1.01; jj = j//40; best = max(best, g(sa, sb, eta1+(1-eta1)*jj/(n//40), eta1+(1-eta1)*(jj+1)/(n//40))); sa = sb
            if sa > 60: break
        assert j % 40 or sa > 60, 'the boxes do not reach sigma = 60'
    # beyond sigma = 60 b: |E|/E0 <= EN cosh(s) (1/(60 s))(1 + 1 + 4 + 2) (|Z| <= 1.1 sigma)
    return max(best, EN*math.cosh(s)*8/(60*s))*(1+1e-9)
bound_c = q('137.035999')
def region(r, sig1, T=1.0, extra=0):       # bound for P(outside {sigma <= sig1, |eta| >= 0.9}) at time T
    g = outside(r['s'], sig1, .9); return g, up((r['num']/(r['U']-r['U00']*q(g)**2)+2*r['c0']+r['rate_per_s']*q(T)+extra)**2)
def trap(lam='1064', w='1', P=1, sig1=4.0, eta1=.9, N=8, N1=5, verbose=True, spin=True, T=1.0, be=None):
    B = beam(lam, w, q(P)); om = q('45.5633525291')/q(lam)/MR; al = alpha_iv(om); F = B['F']; k = B['k']*A0; M = MT
    U = al/4*(B['E0']+2*B['Fm'])**2; U00 = al/4*B['E0']**2; x00 = U-U00
    w0 = lambda h, g: 2*pi/iv.sqrt(al*k**2*(B['E0']*h-g**2)/(2*M))*TA*1e6       # true small oscillations (us): |E|^2 = E0^2-k^2 sum (E0 h_j-g_j^2) R_j^2+...
    Kx = al/4*k**2*F*B['Fss']/2; Kz = al/4*k**2*(F*B['Fcc']-B['Fc']**2)          # X <= x00 + Kx rho^2 + Kz z^2
    Ox = iv.sqrt(2*Kx/M); Oz = iv.sqrt(2*Kz/M); E0 = Ox+Oz/2; lapQ = 4*Kx+2*Kz; D = al/2*k**2*(F**2-B['Fc']**2)
    sx2, sz2 = 1/(2*M*Ox), 1/(2*M*Oz)
    J4 = 4*(F**2-2*B['Fc']**2+B['Fcc']**2+B['Fss']**2/2); Jz = 4*(F*B['Fcc']-B['Fc']**2)-4*(B['Fc3']*B['Fc']-B['Fcc']**2)
    dLap = al/4*k**2*(2*(F**2-B['Fc']**2)-2*(B['E0']**2-B['Fss']**2/4-(B['Fc']+B['Fcc'])**2/4)+k**2/2*(sx2*J4+sz2*Jz))     # >= Lap Q - <Lap X>
    y02 = (E0+x00)**2+dLap/(2*M)
    y0 = iv.sqrt(y02)                                                         # >= |(K+X)psi_0|
    fF, fo = up(F), up(om); v1 = math.sqrt(2.2*up(y0)/1838.2); v2 = 2.3*up(y0+iv.sqrt(D/(2*M)))/1838.2
    be = be or bound.best_beta(fF, fo, N, N1, v1, v2)[0]; r = bound.run(iv, iv.mpf(up(F)), om, N, N1, [str(x) for x in be], q(up(al)), spin=spin)
    dlt = r['dV']+r['w0']; y1 = up(y0)*1.6                                     # bootstrap: |(K+X)psi_t| <= y0 + 2 (dV + w0 + w1 v(t)), v <= sqrt(2 y1/M)
    yt = y0+2*(dlt+r['w1']*iv.sqrt(2*q(y1)/M)); assert up(yt) < y1
    vv1 = iv.sqrt(2*yt/M); vv2 = 2*iv.sqrt(yt**2+D/(2*M))/M     # v1, v2 above are only guesses for the choice of the weights
    rate = r['R'][0]+r['R'][1]*vv1+r['R'][2]*vv2; c0 = r['c0'][0]+r['c0'][1]+r['c0'][2]*vv1
    g = outside(B['s'], sig1, eta1); U1 = al/4*B['E0']**2*q(g)**2
    pc = iv.sqrt(yt**2+D/(2*M))/(U-U1); per_s = rate/TA; Dl = 2*c0+per_s*q(T); pout = (pc+Dl)**2
    out = dict(depth_uK=U00*EK*1e6, E0_uK=E0*EK*1e6, x00_uK=x00*EK*1e6, dLap_part=dLap/lapQ, F=F, al=al, s=B['s'], b_um=B['b']*1e6, U=U, U00=U00, tx=w0(B['hx'], B['Fss']/2), ty=w0(B['hy'], q(0)), tz=w0(B['hz'], (B['Fc']+B['Fcc'])/2), Ox_uK=Ox*EK*1e6, Oz_uK=Oz*EK*1e6, period_us=2*pi/Ox*TA*1e6, period_z_us=2*pi/Oz*TA*1e6, num=iv.sqrt(yt**2+D/(2*M)), DM_uK=iv.sqrt(D/(2*M))*EK*1e6, scat=8*pi/3*al**2*k**4*bound_c*B['E0']**2/(8*pi)/om/TA, bare=F/om, V3_8=[float(x.b) for x in r['V'][2:]], y0_uK=y0*EK*1e6, yt_uK=yt*EK*1e6, g2=g*g, pc2=pc**2, c0=c0, rate_per_s=per_s, Delta_T=Dl, pout=pout, dV_rel=dlt/U00, dV=dlt, w1=r['w1'], beta=be,
               rad_um=B['b']*1e6*math.sqrt(1-eta1**2), half_um=B['b']*1e6*sig1, sigma_x_um=iv.sqrt(1/(2*M*Ox))*A0*1e6, sigma_z_um=iv.sqrt(1/(2*M*Oz))*A0*1e6, E0_SI=B['E0']*EF, t_nodelta_us=q('0.01')/dlt*TA*1e6, res=r)
    if verbose:
        for a, v in out.items():
            if a not in ('res', 'num', 'U', 'U00', 'V3_8', 'w1', 'dV', 't_nodelta_us'): print('  %-12s %s' % (a, v if not hasattr(v, 'a') else '%.8g .. %.8g' % (float(v.a), float(v.b))))
    return out
if __name__ == '__main__':
    guard(); print("1064 nm, 1 W, nominal waist 1 um, T = 1 s, order 8/5, weights", WEIGHTS); r = trap(be=list(WEIGHTS))
    print('bounds of V_2..V_8:', ' '.join('%.4g' % x for x in r['V3_8']))
    for sg in (4., 3., 2., 1.5, 1.): g, p = region(r, sg); print('region sigma<=%g: half_length_um=%.3f sup_ratio=%.4f outside<=%.5f' % (sg, sg*up(r['b_um']), g, p))
    print('60 s: outside<=%.5f' % region(r, 4., 60)[1])
    d = 2*up(r['c0'])+up(r['rate_per_s']); f = up(r['bare']); print('excited<=%.4g   bare start: extra norm=%.4g error<=%.4g excited<=%.4g outside<=%.5f' % (d*d, f, d+f, (d+f)**2, region(r, 4., 1., f)[1]))
    s2 = trap(verbose=False, spin=False, be=list(WEIGHTS)); print('without sigma.B terms: delta/depth<=%.3g, 0.01 hbar/delta=%.3g us, rate=%.3g per s' % (up(s2['dV_rel']), .01/up(s2['dV'])*up(TA)*1e6, up(s2['rate_per_s'])))
    sx, om = float(r['sigma_x_um'].a), 2*math.pi/float(r['period_us'].b); a = float(r['rad_um'].b); print('without light: half of the packet outside the radius %.3f um after %.3f us; width after 1 s %.3f m' % (a, math.sqrt(a*a/(2*math.log(2)*sx*sx)-1)/om, sx*om))
    print('RESULT beam done')
