# Gap lemma for R >= 14, program B (ball arithmetic). Own form of every inequality; no code of gap_A.py is used. t = 1/R runs over the CLOSED interval [0, 1/14]:
# all inequalities are written so that t = 0 is allowed, and no case R >= 1000 is needed. usage: gap_B.py [bad]   (bad: false variants, which must be rejected)
import sys
from flint import arb, ctx
ctx.prec = 120; A = arb; sq = lambda x: x.sqrt(); FALSE = sys.argv[1:] == ['bad']; fails = []; NAMES = []; TM = A(1)/14
def cover(name, f, a, b, n=2000):
    """f > 0 on [a, b]: n closed cells of equal length, value of f on the ball that contains the cell"""
    a, b = A(a), A(b); w = (b-a)/n; m = None; NAMES.append(name)
    for i in range(n):
        y = f((a+w*(2*i+1)/2)+(w/2*A('1.000001'))*A(0, 1))
        if not y > 0: fails.append(name); print('%-78s NOT PROVED near %.5f' % (name, float(a+w*i))); return
        m = y.lower() if m is None or y.lower() < m else m
    print('%-78s OK, at least %.3e' % (name, float(m)*(1-1e-3)))
def single(name, y):
    NAMES.append(name); ok = bool(y > 0); print('%-78s %s, %s' % (name, 'OK' if ok else 'NOT PROVED', y.str(5)))
    if not ok: fails.append(name)
D = {k: A(v) for k, v in (dict(e1='1.5', two='.28', pi='.39', z='.78', node='2.1') if not FALSE else dict(e1='.9', two='.2', pi='.25', z='.5', node='2.2')).items()}
# --- eta-operator, lowest level: test function cosh(Q eta) e^|eta|/(1+|eta|), Q >= 4.7. To show (1-e)(2+e)/(1+e) >= 4 Q e exp(-2 Q e) for 0 < e <= .98: the right side is 2 z exp(-z), z = 2 Q e >= 9.4 e; it is <= 2/e always, and <= its value at z = 9.4 e once 9.4 e >= 1
left = lambda e: (1-e)*(2+e)/(1+e)
cover('N0: 0 <= eta <= .2, all Q', lambda e: left(e)-2*A(-1).exp(), 0, '.2'); cover('N0: .2 <= eta <= .98, Q >= 4.7', lambda e: left(e)-2*A('9.4')*e*(A('-9.4')*e).exp(), '.2', '.98')
# eps0(Q) = 4 Q exp(-1.96 Q) decreases for Q >= 1/1.96. In (i): Q = sqrt(p^2-1)-1 >= R/2 - .6 (checked below), and R eps0 decreases in R, so it is largest at R = 14
eps0 = lambda Q: 4*Q*(-A('1.96')*Q).exp()
# --- (i) e1 >= -1/2 - 1/R - g/R^2, g = 1.5: p^2 = R^2/4 + R/2 + g/2. With U = (R-1)/2, V = (R+1)/2: p^2-R+1/4 = U^2 + g/2, p^2-1 = V^2 - (5/4 - g/2), 2U+2V = 2R. So
# R (2 sqrt(p^2-R+1/4) + 2 sqrt(p^2-1) - 2R) = g/(sqrt(u^2+(g/2)t^2)+u) - 2 h/(sqrt(v^2-h t^2)+v), h = 5/4-g/2, u = (1-t)/2, v = (1+t)/2
G2 = D['e1']/2; h_ = A('1.25')-G2
Rv = lambda t: 2*G2/(sq(((1-t)/2)**2+G2*t*t)+(1-t)/2)-2*h_/(sq(((1+t)/2)**2-h_*t*t)+(1+t)/2)
single('(i) Q >= R/2 - .6: squared and divided by t it reads .1 >= (h - .09) t', A('.1')-(h_-A('.09'))*TM)
single('(i) R eps0(R/2 - .6) at R = 14 is below .0015', A('.0015')-14*eps0(A('6.4'))); cover('(i) lowest level of the ion', lambda t: Rv(t)-A('.0015'), 0, TM)
# --- (ii) m = 0 levels except the lowest even and the lowest odd one: energy -.28 - 1/R, (p/R)^2 = .14 + t/2
P = lambda t: D['two']/2+t/2; low = lambda t: t+2*sq(P(t)-t+t*t/4)
cover('(ii) lowest xi with second eta, bound 3.36 p', lambda t: low(t)+A('1.6')*D['node']*sq(P(t))-2, 0, TM); cover('(ii) lowest xi with second eta, bound .64 p^2 (times 1/R)', lambda t: low(t)*t+A('.64')*P(t)-2*t, 0, TM)
cover('(ii) second xi with lowest eta', lambda t: 6*sq(P(t)-t)+2*sq(P(t)-t*t)-A('1.01')*t-2, 0, TM); cover('(iii) m != 0', lambda t: 4*sq(D['pi']/2-t/2)+2*sq(D['pi']/2+t/2-t*t)-A('1.26')*t-2, 0, TM)
single('(ii),(iii) Q >= 4.7 (R = 14 is the smallest case)', sq(P(TM)*196-1)-1-A('4.7')); single('(ii),(iii) eps0(4.7) < .01', A('.01')-eps0(A('4.7')))
# --- second level of int tau (f'^2+f^2), node right of 1/2: g(y) = 2 y/(e^y-1) + y/2 + 1/2 >= 2.1, y = 2t. g is convex: y/(e^y-1) = z coth z - z with z = y/2 and (z coth z)'' = 2 (z coth z - 1)/sinh^2 z >= 0. So g >= g(y0) - 4 |g'(y0)| on [0, 4]; for y >= 4 g >= 2.5
g = lambda y: 2*y/y.expm1()+y/2+A('.5'); dg = lambda y: 2*(y.expm1()-y*y.exp())/y.expm1()**2+A('.5'); a, b = A(1), A(3)
for _ in range(90): m = A(((a+b)/2).mid()); a, b = (a, m) if dg(m) > 0 else (m, b)
single('node beyond 1/2 (convex function, tangent at %.6f)' % float(a), g(a)-4*abs(dg(a))-D['node'])
# --- ionic function phi_A phi_A + phi_B phi_B at z = -.78 - t - 1.5 t^2: sufficient <r12 c^2> < <c> - .001, c = cb + (1/r1B - t) + (1/r2B - t), cb = (1-.78) - 1.5 t^2; one evaluation for all t in [0, 1/14], every term at its worse end
F = lambda x: 4*(-2*x).exp()*(x**3/2+3*x*x/2+3*x/2+A('.75')); fx = lambda x: 4*x*x*(x+A('1.5'))*(-2*x).exp()          # F(x) = int_x^inf fx
R = A(14); far = TM**2*(3*F(R/2)+A('2.2')*F(3*R/4)+A('1.6')*R*fx(3*R/4)); near = TM**4*A(4)/9*12                       # mean of (1/rB-t)^2 for r <= R/2: <= (4/9) t^4 r^2, <r^2 (r+3/2)> = 12; all three parts increase in t
hi = 1-D['z']; lo = hi-A('1.5')*TM**2; root = hi*sq(A(35)/16)+2*sq(near+far); single('ionic function, all R >= 14', lo-root**2-A('.001'))
if FALSE:
    must = ('(i) lowest level', '(ii) lowest xi with second eta, bound 3.36', '(iii) m', 'node beyond', 'ionic'); hit = [any(f.startswith(m) for f in fails) for m in must]; print('RESULT gap B, false variants: %d of %d rejected : %s' % (sum(hit), len(must), 'OK' if all(hit) else 'FAIL'))
else: print('RESULT gap B, enclosure: E2 - E >= .22 - 1/R - 1.5/R^2 for all R >= 14 : %s' % ('OK' if not fails and len(NAMES) == 13 else 'FAIL %s %d' % (fails, len(NAMES))))
