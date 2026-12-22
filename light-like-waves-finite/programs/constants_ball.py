# Constants of the paper, program A: ball arithmetic (python-flint, 200 bits). All bounds are rounded outwards; only the printed decimals are the nearest ones.
# usage: constants_ball.py            all parameter sets of Table 1 and the controls
# A parameter set is (N, g, a0, a1, A1, m0, kf, ks, ep, epp, j, R0). In Section 7 of the paper these are N, g, a_0, a_1, A_1, m_0,
# chi_0, chi_1, delta_0, delta_1, j_0. The last one, R0 = 110, is the lower bound for R in Section 10.
import sys
from flint import arb, fmpq, ctx
ctx.prec = 200
def q(x): return x if isinstance(x, arb) else arb(fmpq(*map(int, _fr(x))))
def _fr(x):
    from fractions import Fraction
    f = Fraction(str(x)); return f.numerator, f.denominator
pi = arb.pi(); E1 = arb(1).exp(); ent = 38*E1
def z(x):                                   # sum over k != 0 of k^2 exp(-x k^2), x > 1
    s = sum((2*k*k*(-x*k*k).exp() for k in range(1, 30)), arb(0)); t = 2*900*(-900*x).exp()
    return s + t*arb(0, 1)*2 + 2*t
def up(x): return float(x.upper())*(1+1e-15)
def lo(x): return float(x.lower())*(1-1e-15)
def series(f, zw, zs):                      # the sum (7.4): polymers with at least two wraps
    r = ent*zs
    if not (r < arb('0.8')): return arb('1e30')
    s = 2*f(1)*arb(1); p = arb(1)            # p = ent^(n-1) zs^(n-2)
    p = ent
    for n in range(2, 401):
        term = f(n)*p*(arb(n*(n-1))/2 + 2*n*zs); s += term; p = p*r
    return 4*zw*zw*(s + term*(r*arb('1.1'))/(1-r*arb('1.1')))
def plain(f, zs):                           # 4 sum f(n) ent^(n-1) zs^n
    r = ent*zs
    if not (r < arb('0.8')): return arb('1e30')
    s = arb(0); p = zs
    for n in range(1, 401):
        term = f(n)*p; s += term; p = p*r
    return 4*(s + term*(r*arb('1.1'))/(1-r*arb('1.1')))
def run(par, verbose=True):
    N, g, a0, a1, A1, m0, kf, ks, ep, epp, j, R0 = [q(x) for x in par]; ok = True; out = []
    def ck(name, cond, val=None):
        nonlocal ok; c = bool(cond); ok &= c; out.append('  %s %-34s %s' % ('ok  ' if c else 'FAIL', name, '' if val is None else val))
    b = N*N/g; w0 = (2*pi/g).sqrt(); s1 = 4*pi**2/g; eta = 4*(-g/2).exp(); e0 = (-A1).exp()
    e1 = e0*(1+1/w0)*(1+eta)/(1-e0)
    ck('(C1) one Gaussian per cell', e1/(1+e1) < 2/w0*(-g/8).exp(), 'ratio %.4f < 1' % up(e1/(1+e1)*w0/2*(g/8).exp()))
    ck('(C2) electric part', 12*(1+ep)*kf+4*(1+epp)*ks <= g/4, 'ratio %.5f <= 1' % up((12*(1+ep)*kf+4*(1+epp)*ks)*4/g))
    r2 = (48*(1+1/ep)*kf+32*(1+1/epp)*ks)*m0/(2*pi**2*b); ck('(C2) ring part', r2 <= 1, 'ratio %.5f <= 1' % up(r2))
    a = a1*(1+eta); qq = a/m0*(12*ks/m0).exp(); Pm = (-a + m0*a.log() - (m0+1).lgamma()).exp()
    dis = arb('1.07')**12*Pm*qq/(1-qq) if qq < 1 else arb(1)
    ck('(C3) disorder', qq < 1 and m0 > a and dis < arb('1e-6'), 'E psi^12 - 1 <= %.2e' % up(dis))
    al, au = w0*a0-A1, w0*a1-A1                # smallest and largest mean number of extra points in a cell
    ck('(C4) extra points', al >= 250, 'mean number between %.1f and %.1f' % (lo(al), up(au)))
    if not al > 0: return False, out, {}
    d12 = (1+arb('1e-6'))**12
    zwL = arb('1.02')*(au+1)*z(arb('0.99')*ks)*d12; zwT = arb('1.02')*(au+1)*z(ks)*d12; hop = arb('1.02')*j*d12; full = (-kf).exp()*d12
    zs = max([full, hop+d12*zwL], key=lambda t: float(t.upper())); zs = arb(up(zs))      # (7.3): hops only or wraps, the factors add
    ck('(C4) activities', ks > 21 and j <= arb('0.004') and ent*zs < arb('0.8') and 4*(au+1)*z(arb('0.99')*ks/2) < arb('0.05'), 'wrap %.3e, any element %.3e, entropy x activity %.3f' % (up(zwL), up(zs), up(ent*zs)))
    u = arb(-(-int(par[0])//400)); lw = u*j.log()-(u+1).lgamma(); ln10 = arb(10).log()     # a heavy cell has at least u hops, weight j^u/u!
    ck('heavy cells', lw < -300*ln10 and au/5 < -lw/2, 'weight <= 10^%.1f, exp(r_+/5) <= 10^%.1f' % (up(lw/ln10), up(au/5/ln10)))
    th = arb(2)/3; f1 = lambda n: arb((n+1)**2*n*n); f2 = lambda n: arb(n**4)
    SY = th**2*au*g*(series(f1, zwL, zs) + plain(f1, zs)/N**2) + arb('1e-50')
    dr = 2*th**2*a/(b*s1*al)
    br = arb(1)/3 - dr - SY - 2*(SY*(arb(1)/3+dr+1/(2*al))).sqrt() + arb(1)/3 - arb('1e-15')
    bL = al/a0*br; ck('(L) longitudinal bound', bL > 0, 'b_L >= %.6f  (S_Y %.2e, ring %.2e)' % (lo(bL), up(SY), up(dr)))
    bT = 4*pi**2*b/a0*series(f2, zwT, zs) + arb('1e-15'); ck('(T) static transverse bound', bT < bL/4, 'b_T <= %.3e' % up(bT))
    if not (bL > 0 and bT < bL/4): return False, out, {}
    bL = arb(lo(bL)); bT = arb(up(bT)); share = arb('0.24')
    k2 = 1+2/al+16*a/(b*s1*al); v0t = a1*g/(2*pi*N); rt = (2*k2*a0/al).sqrt()
    y = ((share*bL).sqrt()-bT.sqrt())/(rt+bT.sqrt()*v0t); y = arb(lo(y)); tT = (bT.sqrt()*(1+y*v0t)+y*rt)**2
    ck('(T) oscillating', tT <= share*bL*(1+arb('1e-12')), 'y >= %.6f, share %.5f, slope in (2.4) <= %.4f' % (lo(y), up(tT/bL), up(bT.sqrt()*v0t+rt)))
    a3 = 10+2*arb(3).cosh()+4*arb('1.5').cosh(); v2 = g*g/(4*pi**2*N*N)      # v0^2/(lam K)
    aeff = a3+(4+2*arb('1.5').cosh())*10/200+j/a0/b/v2; five = 2*arb('1.5').cosh()+60*j/(arb(40).sqrt()*a0*v2.sqrt())
    ck('signal speed', aeff < 40 and five < 5, '%.4f < 40, %.4f < 5' % (up(aeff), up(five)))
    dl = 12*pi*(3*arb(3).sqrt()).exp()*(-3*R0/11).exp()*(R0*R0/3+2*R0/9+arb(2)/27)
    ck('locality', 4*dl < bL/200, '4 delta / b_L <= %.4f' % up(4*dl/bL))
    rho2 = share*bL/arb('1.01'); sm = rho2*(1+dl)/(1-3*rho2/8); ck('smoothness', sm <= share*bL, 'share %.5f' % up(sm/bL))
    left = 1-4*share-4*dl/bL; ck('left for the window', left > arb('0.03'), 'share >= %.4f' % lo(left))
    rho = rho2.sqrt(); C = arb('1.1')*arb(40).sqrt()/3*4/((share*bL).sqrt().sqrt()*rho); c = y*(share*bL).sqrt()*arb('0.999999'); k0 = rho/R0
    res = dict(bL=lo(bL), bT=up(bT), y=lo(y), c=lo(c), C=up(C), ratio=up(C/c), k0=lo(k0), Lmin=up(2*pi/k0), v0=lo(v2.sqrt()), p0=lo(bL-bT), tauV=up(kf))
    out.append('  RESULT c >= %.5e v0, C <= %.2f v0, C/c <= %.3e, k0 >= %.4e, L from %.0f, v0/sqrt(lam K) = %.7f, p0 >= %.5f, weight >= %.3e' % (res['c'], res['C'], res['ratio'], res['k0'], res['Lmin'], res['v0'], res['p0'], lo(left*bL*y)))
    return ok, out, res
SETS = [  # name, parameters, must be accepted
 ('main: N=65536, coupling ratio up to 3', ('65536', '820', '4650', '13950', '103.0', '14800', '5.6', '25.6', '0.19', '0.21', '0.003', '110'), True),
 ('N=65536, equal couplings', ('65536', '800', '11300', '11300', '100.5', '12100', '5.7', '26.3', '0.145', '0.15', '0.003', '110'), True),
 ('N=32768, equal couplings', ('32768', '825', '4550', '4550', '103.6', '4980', '5.75', '23.4', '0.235', '0.29', '0.003', '110'), True),
 ('N=1048576, coupling ratio up to 100', ('1048576', '870', '4800', '480000', '109.2', '484000', '5.8', '33.0', '0.05', '0.05', '0.003', '110'), True),
 ('control: N=16384', ('16384', '825', '4550', '4550', '103.6', '4980', '5.75', '23.4', '0.235', '0.29', '0.003', '110'), False),
 ('control: coupling ratio 10 at N=65536', ('65536', '820', '4650', '46500', '103.0', '48000', '5.6', '25.6', '0.19', '0.21', '0.003', '110'), False),
 ('control: too few first points', ('65536', '820', '4650', '13950', '95.0', '14800', '5.6', '25.6', '0.19', '0.21', '0.003', '110'), False),
 ('control: too much disorder', ('65536', '820', '4650', '13950', '103.0', '14100', '5.6', '25.6', '0.19', '0.21', '0.003', '110'), False),
 ('control: hopping too large', ('65536', '820', '4650', '13950', '103.0', '14800', '5.6', '25.6', '0.19', '0.21', '0.02', '110'), False),
 ('control: cheap wraps', ('65536', '820', '4650', '13950', '103.0', '14800', '5.6', '13.0', '0.19', '0.21', '0.003', '110'), False)]
if __name__ == '__main__':
    good = True
    for name, par, want in SETS:
        ok, out, res = run(par); print('==', name, par); print('\n'.join(out)); print('  ', 'ACCEPTED' if ok else 'REFUSED', '' if ok == want else ' *** UNEXPECTED ***'); good &= ok == want
    print('RESULT constants_ball', 'PASS' if good else 'FAIL'); sys.exit(0 if good else 1)
