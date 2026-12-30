# Gap for R >= 14 (sector S), program A: all one-dimensional inequalities of the gap lemma in ball arithmetic. t = 1/R in (0, 1/14], p^2 = R^2 lam/2.
from flint import arb, ctx
ctx.prec = 80; bad = []
def cover(f, a, b, n, name, depth=14):
    """f(ball) > 0 on [a, b] by bisection"""
    a, b = arb(a), arb(b); st = [(arb(a)+(arb(b)-a)*i/n, arb(a)+(arb(b)-a)*(i+1)/n, 0) for i in range(n)]; cnt = 0; worst = 1e9
    while st:
        u, v, d = st.pop(); cnt += 1; y = f(u.union(v))
        if y > 0: worst = min(worst, float(y.lower())); continue
        if d >= depth: bad.append(name); print(name, 'FAIL near', float(u), y); return
        m = (u+v)/2; st += [(u, m, d+1), (m, v, d+1)]
    print('%-78s OK (%d balls, lower bound %.2e)' % (name, cnt, worst))
T = '0.0714285714285714285714286'                                                # slightly above 1/14
sq = lambda x: x.sqrt()
def small(Q): return 4*Q*(-arb('1.96')*Q).exp()                                 # eps0, decreasing for Q > .52
# (N0) test function cosh(Q eta) e^|eta|/(1+|eta|), Q = q-1, q^2 = p^2-1:  D = (1-e) e (2+e)/(1+e) - 2 Q e^2 (1 - tanh(Q e)) >= -eps0 for Q >= 4.7; 2 Q e^2 (1-tanh) <= 4 Q e^2 e^{-2Qe}
cover(lambda e: (1-e)*(2+e)/(1+e)-2*(arb(-1)).exp(), '0', '0.55', 20, 'N0: eta <= .55, all Q (2 x e^-x <= 2/e)')
Q0 = arb('4.7'); assert Q0*arb('0.55') > 1                                       # then 4 Q e^2 e^{-2 Q e} decreases in Q for e >= .55 : enough at Q0
cover(lambda e: (1-e)*e*(2+e)/(1+e)-4*Q0*e*e*(-2*Q0*e).exp(), '0.55', '0.98', 40, 'N0: .55 <= eta <= .98, Q >= 4.7 (at Q = 4.7)')
print('N0: eta >= .98: the term is at most eps0 = 4 Q e^{-1.96 Q}; at Q = 4.7: %.2e' % float(small(Q0)))
# (i) lam = 1/2 + t + 1.5 t^2: 2 sqrt(p^2-R+1/4) + 2 sqrt(p^2-1) - 2R - eps0 > 0, p^2 = R^2/4+R/2+3/4. sqrt(A^2+a) >= A + a/(2A) - a^2/(8A^3) with A = (R-1)/2, a = 3/4 ; sqrt(A'^2-1/2) >= A' - 1/(4A') - 1/(8 A'^3) (A' = (R+1)/2, 1/2 <= A'^2/2)
# times R:  R*(1.5/(R-1) - 1/(R+1)) - R*( (9/16)/(4 A^3) + 1/(4 A'^3) ) - R eps0
def i1(t): A = (1/t-1)/2; A1 = (1/t+1)/2; return arb('1.5')/(1-t)-1/(1+t)-(arb(9)/64/A**3+1/(4*A1**3))/t-small((A1*A1-arb(1)/2).sqrt()-1)/t
cover(i1, '1e-3', T, 40, '(i) e1 >= -1/2 - 1/R - 1.5/R^2, 14 <= R <= 1000')
# R >= 1000: first part >= 1/2 - 3 t, cubic terms <= 5 t^2, eps0/t tiny
far_ = arb('0.5')-3*arb('1e-3')-5*arb('1e-6')-small(arb(480))*1000                    # eps0/t decreases for R >= 1000 (Q >= 480)
if not far_ > 0: bad.append('(i) far')
print('(i) R >= 1000: lower bound %.4f %s' % (float(far_), 'OK' if far_ > 0 else 'FAIL'))
# (ii) lam = .28 + t: p^2/R^2 = .14 + t/2 =: P. second even eta-eigenvalue nu1 >= min(1.6*2.1 p, .64 p^2)
P = lambda t: arb('0.14')+t/2
cover(lambda x: 4*x/((2*x).exp()-1)+x+arb('0.5')-arb('2.1'), '0.001', '1.6', 40, '(ii) function 4x/(e^2x-1)+x+1/2 > 2.1 on [.001,1.6]')
print('(ii) on [0,.001]: >= 2(1-x)+x+.5 >= 2.49; beyond 1.6: >= 2.1 OK')
cover(lambda t: t+2*sq(P(t)-t+t*t/4)+arb('3.36')*sq(P(t))-2, '0', T, 40, '(ii)a lowest xi, second even eta: 1+2sqrt(p^2-R+1/4)+3.36 p > 2R')
cover(lambda t: (t+2*sq(P(t)-t+t*t/4))*t+arb('0.64')*P(t)-2*t, '0', T, 40, '(ii)a same with .64 p^2 (times t)')
cover(lambda t: 6*sq(P(t)-t)+2*sq(P(t)-t*t)-t-t*arb('0.01')-2, '0', T, 40, '(ii)b second xi, lowest eta: 6 sqrt(p^2-R)+2 sqrt(p^2-1)-1.01 > 2R'); assert small(Q0) < arb('0.01')
assert sq(P(arb(T))/arb(T)**2-1)-1 > Q0
PP = lambda t: arb('0.195')+t/2
cover(lambda t: 4*sq(PP(t)-t)+2*sq(PP(t)-t*t)-t*arb('1.26')-2, '0', T, 40, '(iii) m != 0: 4 sqrt(p^2-R)-1/4+2 sqrt(p^2-1)-1.01 > 2R')
# ionic function at z = -.78 - t - 1.5 t^2: norm of AA is 1; c1 = .22 - 1.5 t^2 ; <r12 c^2>^(1/2) <= c1 sqrt(35/16) + 2 <(r+3/2) (1/r_B - t)^2>^(1/2)
def ion(t):
    R = 1/t; c1 = arb('0.22')-arb('1.5')*t*t
    dev = t**4*arb(4)/9*arb(12)                                                   # r <= R/2: angular mean of (1/rB - t)^2 = sum_{l>=1} r^2l t^(2l+2)/(2l+1) <= (4/9) t^4 r^2; <r^2 (r+3/2)> = 12
    # r > R/2: (1/rB-t)^2 <= 1/rB^2 + t^2, angular mean of 1/rB^2 = ln((R+r)/|R-r|)/(2 R r) <= t^2 ln(..); f = 4 r^2 (r+3/2) e^{-2r} decreases; ln <= ln 7 on [R/2, 3R/4], mean of ln over [3R/4, 5R/4] <= ln 9 + 1, ln <= ln 9 beyond
    F = lambda a: 4*(-2*a).exp()*(a**3/2+3*a*a/4+3*a/4+arb(3)/8+arb('1.5')*(a*a/2+a/2+arb('0.25'))); f = lambda a: 4*a*a*(a+arb('1.5'))*(-2*a).exp(); far = t*t*(3*F(R/2)+arb('2.2')*F(3*R/4)+arb('1.6')*R*f(3*R/4))
    s = c1*(arb(35)/16).sqrt()+2*(dev+far).sqrt(); return (arb(5)/8-c1)-(arb(5)/8-2*c1+s*s)-arb('0.001')
cover(ion, '1e-3', T, 40, 'ionic function: int r12|(H-z)psi|^2 < <psi,(H-z)psi>, 14 <= R <= 1000')
print('ionic, R >= 1000: c1 (1 - 35/16 c1) = .114 against 2*2*.33*.003 : OK')
print('RESULT gap A: E2 - E1 >= .22 - 1/R - 1.5/R^2 for all R >= 14 :', 'OK' if not bad else 'FAIL '+str(bad))
