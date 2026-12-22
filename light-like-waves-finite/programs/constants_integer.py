# Constants of the paper, program B: integers and fractions only, directed rounding, no code shared with constants_ball.py.
# Differences: series summed in closed form, Poisson weight by Stirling's bound, exponentials by a Taylor series in integers.
# A parameter set is N g a_0 a_1 A_1 m_0 chi_0 chi_1 delta_0 delta_1 j_0 (Section 7 of the paper) and the lower bound R0 = 110 for R (Section 10);
# in the code chi_0 = kf, chi_1 = ks, delta_0 = ep, delta_1 = epp, j_0 = j. The checks use exact fractions; the printed decimals are the nearest ones.
import sys
from fractions import Fraction as F
from math import isqrt, factorial
B = 320; ONE = 1 << B
def dn(x): return F((x.numerator << B)//x.denominator, ONE)
def uP(x): return F(-((-x.numerator << B)//x.denominator), ONE)
def exp2(x):                                # (lower, upper) bounds of e^x
    if x < 0: l, h = exp2(-x); return dn(1/h), uP(1/l)
    k = 0; y = x
    while y > F(1, 4): y /= 2; k += 1
    P = B+80; one = 1 << P; yl = (y.numerator << P)//y.denominator; yh = yl+1
    sl = tl = one; sh = th = one; n = 0
    while th > 1:
        n += 1; tl = tl*yl//(n << P); th = th*yh//(n << P)+1; sl += tl; sh += th
        if n > 400: break
    sh += 4
    for _ in range(k): sl = sl*sl >> P; sh = (sh*sh >> P)+1
    return F(sl, one), F(sh, one)
def rt(x, hi):
    n = (x.numerator << 2*B)//x.denominator; r = isqrt(n); return F(r+1, ONE) if hi else F(r, ONE)
def atan_inv(m):                            # arctan(1/m), lower and upper
    s = F(0); k = 0
    while k < 260: s += F((-1)**k, (2*k+1)*m**(2*k+1)); k += 1
    e = F(1, (2*k+1)*m**(2*k+1)); return s-e, s+e
a5, a239 = atan_inv(5), atan_inv(239); PIl = dn(16*a5[0]-4*a239[1]); PIh = uP(16*a5[1]-4*a239[0])
eu = lambda x: exp2(x)[1]; el = lambda x: exp2(x)[0]
ENT = 38*eu(F(1))
def z(x): return uP(sum(2*k*k*eu(-x*k*k) for k in range(1, 8)) + F(1, 10**90))      # x >= 10: the terms k >= 8 are below 1e-90
def polysum(p, deg, r):                     # sum over m >= 0 of p(m) r^m, by forward differences
    v = [F(p(m)) for m in range(deg+1)]; tot = F(0); rj = F(1)
    for j in range(deg+1):
        tot += v[0]*rj/(1-r)**(j+1); v = [v[i+1]-v[i] for i in range(len(v)-1)]; rj *= r
    return uP(tot)
def series(f, zw, zs):
    r = uP(ENT*zs)
    if r >= F(4, 5): return F(10**30)
    s = 2*f(1) + ENT*(polysum(lambda m: F(f(m+2)*(m+2)*(m+1), 2), 6, r) + 2*zs*polysum(lambda m: f(m+2)*(m+2), 5, r))
    return uP(4*zw*zw*s)
def plain(f, zs):
    r = uP(ENT*zs); return F(10**30) if r >= F(4, 5) else uP(4*zs*polysum(lambda m: f(m+1), 4, r))
def ipow_up(x, n):
    r = F(1)
    while n:
        if n & 1: r = uP(r*x)
        x = uP(x*x); n >>= 1
    return r
def run(par):
    N, g, a0, a1, A1, m0, kf, ks, ep, epp, j, R0 = [F(x) for x in par]; ok = True; out = []
    def ck(name, cond, val=''):
        nonlocal ok; ok &= bool(cond); out.append('  %s %-28s %s' % ('ok  ' if cond else 'FAIL', name, val))
    fl = float
    b = N*N/g; w0l = rt(2*PIl/g, False); w0h = rt(2*PIh/g, True); eta = 4*eu(-g/2); e0 = eu(-A1); e1 = e0*(1+1/w0l)*(1+eta)/(1-e0)
    ck('(C1)', e1/(1+e1)*w0h < 2*el(-g/8))
    ck('(C2) electric', 12*(1+ep)*kf+4*(1+epp)*ks <= g/4); ck('(C2) ring', (48*(1+1/ep)*kf+32*(1+1/epp)*ks)*m0 <= 2*PIl**2*b)
    a = uP(a1*(1+eta)); qq = uP(a/m0*eu(12*ks/m0)); m = int(m0)
    pm = uP(ipow_up(uP(a/m0*eu(1-a/m0)), m)/rt(2*PIl*m0, False)) if a < m0 else F(1)     # m! >= sqrt(2 pi m) (m/e)^m
    dis = uP(F(107, 100)**12*pm*qq/(1-qq)) if qq < 1 else F(1); dis = min(dis, F(1)) if dis >= 1 else dis; ck('(C3)', dis < F(1, 10**6), 'E psi^12 - 1 <= %.2e' % fl(dis))
    al = dn(w0l*a0-A1); au = uP(w0h*a1-A1); ck('(C4) extra points', al >= 250, '%.1f to %.1f' % (al, au))
    if al <= 0: return False, out, {}
    d12 = uP((1+F(1, 10**6))**12); zw = lambda k: uP(F(102, 100)*(au+1)*z(k)*d12); zL = zw(F(99, 100)*ks); zT = zw(ks)
    zs = max(uP(eu(-kf)*d12), uP(d12*(F(102, 100)*j+zL)))        # a spatial element has hops only or wraps: sum of both
    ck('(C4) activities', ks > 21 and j <= F(4, 1000) and ENT*zs < F(4, 5) and 4*(au+1)*z(F(99, 200)*ks) < F(1, 20), 'wrap %.3e any %.3e' % (zL, zs))
    u = -(-int(N)//400); iw = factorial(u)/j**u; n = int(iw)      # heavy cell: at least u hops, 1/weight = u!/j^u, exact
    d = int((n.bit_length()-1)*0.30102)                              # then 10^d <= n
    while n >= 10**(d+1): d += 1
    ck('heavy cells', d >= 300 and eu(2*au/5) < iw, 'weight <= 10^-%d, exp(r_+/5) = 10^%.1f' % (d, fl(au)/5/2.302585093))
    f1 = lambda n: (n+1)**2*n*n; f2 = lambda n: n**4
    SY = uP(F(4, 9)*au*g*(series(f1, zL, zs)+plain(f1, zs)/N**2))+F(1, 10**50); s1b = 4*PIl**2*N*N/(g*g)
    dr = uP(F(8, 9)*a/(s1b*al)); bL = al/a0*(F(2, 3)-dr-SY-2*rt(SY*(F(1, 3)+dr+1/(2*al)), True)-F(1, 10**15)); ck('(L)', bL > 0, 'b_L >= %.6f' % bL)
    bT = 4*PIh**2*b/a0*series(f2, zT, zs)+F(1, 10**15); ck('(T) static', 4*bT < bL, 'b_T <= %.3e' % bT)
    if not (bL > 0 and 4*bT < bL): return False, out, {}
    bL = dn(bL); bT = uP(bT); sh = F(24, 100); k2 = 1+2/al+16*a/(s1b*al); v0t = a1*g/(2*PIl*N); rr = rt(2*k2*a0/al, True); sb = rt(bT, True)
    y = dn((rt(sh*bL, False)-sb)/(rr+sb*v0t)); tT = (sb*(1+y*v0t)+y*rr)**2; ck('(T) oscillating', tT <= sh*bL*(1+F(1, 10**12)), 'y >= %.6f, slope in (2.4) <= %.4f' % (y, sb*v0t+rr))
    ch3 = (eu(F(3))+eu(F(-3)))/2; ch15 = (eu(F(3, 2))+eu(F(-3, 2)))/2; v2l = g*g/(4*PIh**2*N*N)
    ck('signal speed', 10+2*ch3+4*ch15+(4+2*ch15)*F(10, 200)+j/a0/b/v2l < 40 and 2*ch15+60*j/(rt(F(40), False)*a0*rt(v2l, False)) < 5)
    dl = uP(12*PIh*eu(3*rt(F(3), True))*eu(-3*R0/11)*(R0*R0/3+2*R0/9+F(2, 27))); ck('locality', 800*dl < bL)
    rho2 = sh*bL/F(101, 100); ck('smoothness', rho2*(1+dl)/(1-3*rho2/8) <= sh*bL); left = 1-4*sh-4*dl/bL; ck('left', left > F(3, 100), 'share >= %.4f' % left)
    C = F(11, 10)*rt(F(40), True)/3*4/(rt(rt(sh*bL, False), False)*rt(rho2, False)); c = y*rt(sh*bL, False)*F(999999, 1000000); k0 = rt(rho2, False)/R0
    res = dict(bL=fl(bL), bT=fl(bT), y=fl(y), c=fl(c), C=fl(C), ratio=fl(C/c), k0=fl(k0), Lmin=fl(2*PIh/k0), v0=fl(rt(v2l, False)), p0=fl(bL-bT))
    out.append('  RESULT c >= %.5e v0, C <= %.2f v0, C/c <= %.3e, k0 >= %.4e, L from %.0f, v0/sqrt(lam K) = %.7f, p0 >= %.5f, weight >= %.3e' % (*(res[k] for k in ('c', 'C', 'ratio', 'k0', 'Lmin', 'v0', 'p0')), left*bL*y))
    return ok, out, res
M = '65536 820 4650 13950 103.0 14800 5.6 25.6 0.19 0.21 0.003 110'
S = [('Theorem 1.1', M, 1), ('N=65536, equal couplings', '65536 800 11300 11300 100.5 12100 5.7 26.3 0.145 0.15 0.003 110', 1),
     ('N=32768, equal couplings', '32768 825 4550 4550 103.6 4980 5.75 23.4 0.235 0.29 0.003 110', 1), ('N=2^20, ratio 100', '1048576 870 4800 480000 109.2 484000 5.8 33.0 0.05 0.05 0.003 110', 1),
     ('control N=16384', '16384 825 4550 4550 103.6 4980 5.75 23.4 0.235 0.29 0.003 110', 0), ('control ratio 10', M.replace('13950', '46500').replace('14800', '48000'), 0),
     ('control few first points', M.replace('103.0', '95.0'), 0), ('control disorder', M.replace('14800', '14100'), 0), ('control hopping', M.replace('0.003', '0.02'), 0), ('control cheap wraps', M.replace('25.6', '13.0'), 0)]
if __name__ == '__main__':
    good = True
    for name, par, want in S:
        ok, out, res = run(par.split()); print('==', name, '|', par); print('\n'.join(out)); print('  ', 'ACCEPTED' if ok else 'REFUSED', '' if ok == bool(want) else '*** UNEXPECTED ***'); good &= ok == bool(want)
    print('RESULT constants_integer', 'PASS' if good else 'FAIL'); sys.exit(0 if good else 1)
