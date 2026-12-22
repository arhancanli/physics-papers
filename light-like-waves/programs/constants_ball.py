"""All numerical constants of the paper except Lemma 4.1, in ball arithmetic (200 bits, library FLINT).

Every line names the place in the paper, prints a certified upper or lower bound (rounded outwards) and compares it with the
number printed there.  Three controls with wrong data must be refused.  Exit status 0 only if everything is as expected."""
import sys
from fractions import Fraction as F
from math import comb
from flint import arb, fmpz, ctx
ctx.prec = 200
pi = arb.pi()
def q(x):
    x = F(x); return arb(x.numerator)/arb(x.denominator)
def frac(x):                                    # an exact ball centre as a fraction
    m, e = x.man_exp(); m, e = int(m), int(e); return F(m)*F(2)**e
def out(x, up, d=5):                            # d significant digits, rounded away from the value (up) or down
    v = frac(x.upper() if up else x.lower()); assert v > 0
    e = 0
    while v >= 10: v /= 10; e += 1
    while v < 1: v *= 10; e -= 1
    n = v*10**(d-1); k = -((-n.numerator)//n.denominator) if up else n.numerator//n.denominator
    return "%.*g" % (d, float(F(k)*F(10)**(e-d+1)))
fails = []
def upper(place, x, bound, d=5):
    ok = bool(x < q(bound)); fails.extend([] if ok else [place]); print("%-62s <= %-11s < %-8s %s" % (place, out(x, True, d), bound, "ok" if ok else "FAIL"))
def lower(place, x, bound, d=5):
    ok = bool(x > q(bound)); fails.extend([] if ok else [place]); print("%-62s >= %-11s > %-8s %s" % (place, out(x, False, d), bound, "ok" if ok else "FAIL"))

# ---- Section 4: monopole loops -------------------------------------------------------------------------------------------
# closed walks on Z^3 with 2n steps: binom(2n,n) sum_k binom(n,k)^2 binom(2k,k); on Z: binom(2n,n)
def c3(n): return comb(2*n, n)*sum(comb(n, k)**2*comb(2*k, k) for k in range(n+1))
assert [c3(n) for n in range(4)] == [1, 6, 90, 1860]
def loops(s, L=6, T0=q('3/40'), T1=q('2/5'), sp=q('2/5'), Nm=240):
    """upper bounds for (4.4) and for the winding term"""
    b0, b1 = 2*pi*pi*T0, 2*pi*pi*T1; X, Y = (-2*b0).exp(), (-2*b1).exp()
    e = 6*Y*Y/s+6*X*Y/sp
    for b in range(1, 21):                      # l1 = 2b <= 40, l0 = 2a, l0+l1 <= Nm: exact terms
        an = (4*b*b//3)//2; yb = Y**b*c3(b); xa = X**max(0, 3-b)
        for a in range(max(0, 3-b), (Nm-2*b)//2+1):
            e += arb(fmpz(comb(2*a+2*b, 2*b)*comb(2*a, a)))*xa*yb*(arb(an*an)/s+arb((2*a*b)**2)/sp); xa *= X
    # tail 1, n = l0+l1 > Nm: all walks together weigh g^n, and the areas are at most n^2/6 and n^2/4; ((n+1)/n)^4 < 1.05
    g = 2*(-b0).exp()+6*(-b1).exp()
    if not g < q('0.7'): return None
    A4 = 1/(36*s)+1/(16*sp); t = A4*arb(Nm+1)**4*g**(Nm+1)/(1-g*q('1.05'))
    # tail 2, l1 >= 42: n^4 <= 24*20^4 e^{n/20}, and sum_{l0} binom(l0+l1,l0) x^{l0} = (1-x)^{-l1-1}
    z = (arb(1)/20).exp(); den = 1-2*(-b0).exp()*z; y = 6*(-b1).exp()*z/den
    if not (den > 0 and y < q('0.2')): return None
    t += 24*arb(20)**4*A4*y**42/(1-y)/den
    # winding loops: l1 >= L, at most binom(l0+l1,l0) 2^l0 6^l1 walks, n^2 <= 2*20^2 e^{n/20}; decreasing in L for L >= 6
    assert y*q('49/36') < 1
    return 4*pi*pi*(e+t), 4*pi*pi*arb(L*L)/(16*s)*800*y**L/(1-y)/den, g, b0, b1
print("Section 4")
upper("Lemma 4.4, coefficient (12 s + 4 s') Theta_1 at s = 1/40", (12*q('1/40')+4*q('2/5'))*q('2/5'), '0.7601')
assert F(2, 5)*(4*F(2, 5)+12*F(3, 40)) == 1; print("%-62s =  1 (exact)" % "Lemma 4.4, coefficient s'(4 Theta_1 + 12 Theta_0)")
lo, wind, g, b0, b1 = loops(q('1/100000')); hi = loops(q('1/40'))
lower("beta_0", b0, '1.4804'); lower("beta_1", b1, '7.8956')
upper("2 exp(-beta_0) + 6 exp(-beta_1)", g, '0.46')
upper("contractible loops (4.4) at s = 1e-5", lo, '0.00086'); upper("contractible loops (4.4) at s = 1/40", hi[0], '0.00075')
upper("winding loops at s = 1e-5, L = 6", wind, '0.00012'); upper("sum of both, at the smallest s", lo+wind, '0.001')

# ---- Section 5: charge loops ---------------------------------------------------------------------------------------------
print("Section 5")
gr = (1+arb(5).sqrt())/2; upper("max of x(1+x)e^{-x}, at x = (1+sqrt 5)/2", gr*(1+gr)*(-gr).exp(), '0.841')
upper("S(1/16)", q('0.841')/16*((1-q('12/16'))**-2-1), '0.789')

# ---- Section 7: no charge hopping. r = U/K, u = 16 r; the used fraction is increasing in r and lambda --------------------
print("Section 7")
def used(lo, hi, lam, r=q('1/1280')):           # 4u times the two integrals outside (lo,hi) sqrt(UK lambda)
    return 4*16*r*((lam/r).sqrt()/(2*hi)+1/(16*r*hi**2))+q('64/5')*lo**2*(lo*16*(r*lam).sqrt()).cosh()
upper("window (1/6,7/2), lambda <= 3/2, used fraction", used(q('1/6'), q('7/2'), q('3/2')), '0.9966')
upper("window (1/5,3), lambda <= 1/50, used fraction", used(q('1/5'), q(3), q('1/50')), '0.9987')
upper("part (ii), coefficient of sqrt(UK)|kappa|", (160/q('79.92')).sqrt(), '1.42'); upper("part (ii), coefficient of K|kappa|^2", 1/q('79.92'), '0.0126')
for r, b in (('1/1280', '1.42'), ('1/12800', '1.03'), ('1/64000', '1.006')): upper("part (iii), upper prefactor at U/K = "+r, 1/(q('0.999')*(1-640*q(r))).sqrt(), b)
for r, b in (('1/1280', '0.98'), ('1/64000', '0.998')): lower("part (iii), lower prefactor at U/K = "+r, (1-q(r).sqrt()-q('1/1000000')).sqrt(), b)

# ---- Section 8: weights and time filter ----------------------------------------------------------------------------------
print("Section 8")
ch = lambda x: arb(x).cosh()
upper("weighted column sum of A, first", 8+8*ch(1), '24'); upper("weighted column sum of A, second", 10+2*ch(2)+4*ch(1), '24')
upper("weighted column sum of M", 2+2*ch(2)+8*ch(1), '22')
upper("filter, 1 + pi^2/(X^2-pi^2) at X = 4.85", 1+pi*pi/(q('4.85')**2-pi*pi), '1.75')
t0 = arb('4.49340945790906'); a, b = t0-q('1e-12'), t0+q('1e-12'); assert a.sin() < 0 and (a.sin()-a*a.cos())*(b.sin()-b*b.cos()) < 0
t0 = a.union(b)                                  # contains the solution of tan x = x
m = None                                         # maximum of (pi/2X)(1+|sin X|) on [pi, theta_0], by subdivision
for i in range(20000):
    X = (pi+(t0-pi)*q(F(i, 20000))).union(pi+(t0-pi)*q(F(i+1, 20000))); v = (pi/(2*X)*(1-X.sin())).upper(); m = v if m is None or v > m else m
upper("filter, max of (pi/2X)(1+|sin X|) on [pi, theta_0]", m, '0.701')
upper("filter, |sin theta_0|/theta_0", -t0.sin()/t0, '0.218')
upper("filter, integral of epsilon up to 4.85", 1-t0.sin()+q('0.218')*(q('4.85')-t0), '2.055'); upper("filter, last case", pi/(2*t0)*q('2.055'), '0.72')

# ---- Section 9: budget in units of D_*. Every term is monotone in D_* >= 40 and M_0 >= 2, so (40,2) is the worst case -----
print("Section 9")
eta = q('1/100')
def budget(D=arb(40), M0=arb(2), C=arb(100)):
    ms = M0*D; x = 1/(80*M0); beta = (q('7/4')*ms+eta)/(1-x); b = eta+q('9/400')*D; cc = (1+arb(3).sqrt())/2*(q('9/5')/90).sqrt()
    S = ((q('1.381')+eta+b).sqrt()+cc*D.sqrt())**2/D
    wT2 = (C*q('9/10'))**2*M0/90; fast = pi*pi*M0/(wT2-pi*pi); slow = q('1.003')*q('1/10')
    return (beta+b)/ms, cc, S, q('0.999')/2-S, fast, slow, q('0.999')/2-S-fast-slow
B = budget()
upper("Step 2, (beta + b)/m_*", B[0], '1.8'); upper("Step 3, coefficient of sqrt(D_*)", B[1], '0.1933'); upper("Step 3, S_T(k)/D_*", B[2], '0.19')
lower("Step 4, what is missing", B[3], '0.30'); upper("Step 5, high energies", B[4], '0.117'); upper("Step 6, very low energies", B[5], '0.101')
lower("Step 7, the window", B[6], '0.08')

# ---- Table 1, Theorem 2.4 (iii), Section 11 ------------------------------------------------------------------------------
print("Table 1 (V = K/16, J = V/16, K = 1), and p_0")
p0 = lambda u0: q('0.999')*(1-40*u0)-q('1.39')*u0
V, K, J = q('1/16'), arb(1), q('1/256'); tau = arb(16)
for U, row in (('1/1280', ('39.9', '3.55', '0.0034', '1450', '0.0017', '0.48', 3565)), ('1/12800', ('759', '2.49', '0.0011', '1020', '0.0021', '0.94', 2986))):
    U_ = q(U); u = U_*tau; s = u/(1-40*u); M0 = 2+tau*(U_*(12*K+J)).sqrt(); v = ((24*K+J)*(U_+44*V)).sqrt()/2
    R1 = (300*(24*K+J)/v*(1/(4*v*tau)+1/pi)).log()/2; k0 = 1/(10*R1*(90*M0).sqrt()); c = (U_*K).sqrt()/8; C = 100*M0*v
    lower("U = K/%s: transverse response" % U[2:], q('0.999')/s, row[0]); upper("   M_0", M0, row[1]); lower("   c", c, row[2]); upper("   C", C, row[3])
    lower("   k_0", k0, row[4], 4); lower("   p_0", p0(u), row[5]); lower("   smallest L, above", 2*pi/k0, str(row[6]-1)); upper("   smallest L, at most", 2*pi/k0, str(row[6]))
    if U == '1/1280': upper("   C/c", C/c, '413000'); upper("   C 2 pi/L < 2V for L above", pi*C/V, '73000'); upper("   v", v, '4.07')
lower("p_0 at the edge of the region, u_0 = 1/80", p0(q('1/80')), '0.48'); lower("p_0 at u_0 = 1e-5", p0(q('1/100000')), '0.998')

# ---- controls ------------------------------------------------------------------------------------------------------------
print("Controls (must be refused)")
x = loops(q('1/100000'), T0=q('3/80')); ctl = [("Theta_0 halved, loops < 1e-3", bool(x and x[0]+x[1] < q('1/1000'))),
    ("window (1/5,3) at lambda = 3/2", bool(used(q('1/5'), q(3), q('3/2')) < q('0.999'))), ("C halved in Section 9", bool(budget(C=arb(50))[4] < q('0.117')))]
for n, bad in ctl: print("control %-40s -> %s" % (n, "ACCEPTED (an error)" if bad else "refused")); fails.extend([n] if bad else [])
print("RESULT constants_ball:", "VERIFIED" if not fails else "FAILED "+"; ".join(fails)); sys.exit(1 if fails else 0)
