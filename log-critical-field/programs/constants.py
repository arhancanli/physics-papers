# (a) I_2, I_3 in ball arithmetic (Arb): I_d = pi^(-1/2) INT_0^oo t^(-1/2) p(t)^d dt, p(t) = exp(-2t) I_0(2t).   (b) table of the two constants, cut and rounded to the safe side.
# (c) the upper bound for the critical field for arrays in SI units.   usage: constants.py [control]
import sys, math
from flint import arb, acb, ctx
ctx.prec = 100; T = 4000
def p(t): return (-2*t).exp()*(2*t).bessel_i(acb(0))
def enclosure(d):
    a = arb('1e-6'); pts = [a]+[arb(x) for x in ('0.25', 1, 2, 4, 8, 16, 32)]+[arb(T).sqrt()]                     # t = s^2
    mid = sum((acb.integral(lambda s, _: 2*p(s*s)**d, acb(u), acb(v)).real for u, v in zip(pts, pts[1:])), arb(0))
    c = arb('0.62')/8+(arb(2)/3)*(-arb(T)).exp()*(4*arb.pi()*T).sqrt()*T                                             # t >= T: p within (4 pi t)^(-1/2) [1-e^-t, 1+c/t]
    e = arb(d)/2-arb(1)/2; main = (4*arb.pi())**(-arb(d)/2)*arb(T)**(-e)/e
    return (mid+main*(1-(-arb(T)).exp())**d)/arb.pi().sqrt(), (mid+2*a+main*(1+c/T)**d)/arb.pi().sqrt()
I = {d: enclosure(d) for d in (2, 3)}
if len(sys.argv) > 1:
    wrong = I[2][1]**2*arb('2.42') < 1 or I[3][1]**2*arb('4.83') < 1; print('control: larger ranges of U/J', 'accepted, this must not happen' if wrong else 'REFUSED'); sys.exit(0 if wrong else 1)
for d in (2, 3): print('I_%d in [%.9f, %.9f]' % (d, float(I[d][0])-1e-9, float(I[d][1])+1e-9))
ok = I[2][1]**2*arb('2.41') < 1 and I[3][1]**2*arb('4.82') < 1
for d in (3, 2):
    lo = []; up = []
    for x in ('0.01', '0.1', '1', '4'):
        v = 1-I[d][1]*(arb(x)/2).sqrt(); w = 1/(1+arb(x)/(16*d)); lo.append(math.floor(float(v)*1e4-1e-6)/1e4); up.append(math.ceil(float(w)*1e4+1e-6)/1e4)
    print('table d=%d lower' % d, *('%.4f' % x for x in lo)); print('table d=%d upper' % d, *('%.4f' % x for x in up))
kB, Phi, mu0 = 1.380649e-23, 2.067833848e-15, 4e-7*math.pi
for name, a, J, x in (('A', 1e-6, 1., 1.), ('B', 1e-5, 24., .01), ('C', 2e-8, 10., 1.)):
    g2J = J*kB*mu0*a/(Phi/2/math.pi)**2; m2 = g2J/(1+x/48); unit = Phi/2/math.pi/a**2; nb = 1-.45535*math.sqrt(x/2)
    print('array %s: g2J = %.2g, screening length %.3g, ln = %.2f, companion lower bound %.3g T, upper bound %.3g T' % (name, g2J, g2J**-.5, -.5*math.log(g2J), unit/(1/math.pi+2*math.pi/(g2J*nb**2)), unit*g2J/(1+x/48)/4*math.log(32/m2)))
e = .01; nu = 100.                                       # size of the logarithm that the proof as written needs: b^eps >= 40 eps^-3 (2 nu^3+2), nu = ln b, eps = 1/100
for _ in range(200): nu = math.log(40/e**3*(2*nu**3+2))/e
print('threshold: nu >= %.0f' % nu); print('RESULT constants '+('ok' if ok else 'FAILED')); sys.exit(0 if ok else 1)
