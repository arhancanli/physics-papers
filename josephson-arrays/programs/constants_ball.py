# Program A (ball arithmetic, Arb): I_d = mean of eps^(-1/2) over the Brillouin zone, W_3 = mean of 1/eps, eps = 2 sum_j (1 - cos p_j).
# With p(t) = exp(-2t) I_0(2t):  I_d = pi^(-1/2) INT_0^oo t^(-1/2) p(t)^d dt,  W_3 = INT_0^oo p(t)^3 dt.  Enclosures from both sides.
# usage: python3 constants_ball.py [control]
import sys
from flint import arb, acb, ctx
ctx.prec = 100
T = 4000
def p(t): return (-2*t).exp()*(2*t).bessel_i(acb(0))
def enclosure(d, half):
    # t = s^2, dt = 2 s ds ; middle part by rigorous quadrature
    f = (lambda s, _: 2*p(s*s)**d) if half else (lambda s, _: 2*s*p(s*s)**d)
    a = arb('1e-6'); pts = [a] + [arb(x) for x in ('0.25', 1, 2, 4, 8, 16, 32)] + [arb(T).sqrt()]
    mid = sum((acb.integral(f, acb(u), acb(v)).real for u, v in zip(pts, pts[1:])), arb(0))
    head = 2*a if half else a*a                                  # 0 <= p <= 1
    # t >= T:  (4 pi t)^(-1/2) (1 - e^(-t))  <=  p(t)  <=  (4 pi t)^(-1/2) (1 + c/t)
    # (p(t) = (1/pi) INT_0^pi exp(-4 t sin^2(k/2)) dk, v = 2 sin(k/2), dk = dv/sqrt(1-v^2/4); 1/sqrt(1-w^2) <= 1+0.62 w^2 for w <= 1/2)
    c = arb('0.62')/8 + (arb(2)/3)*(-arb(T)).exp()*(4*arb.pi()*T).sqrt()*T
    e = arb(d)/2 - 1 + (arb(1)/2 if half else 0)                 # INT_T^oo t^(-1-e) dt = T^(-e)/e
    main = (4*arb.pi())**(-arb(d)/2)*arb(T)**(-e)/e
    lo = mid + main*(1 - (-arb(T)).exp())**d; hi = mid + head + main*(1 + c/T)**d
    if half: lo, hi = lo/arb.pi().sqrt(), hi/arb.pi().sqrt()
    return lo, hi
def down(x, k):                                                  # largest k-digit decimal certified to be <= x
    n = int(float(x)*10**k) + 1
    while not (arb(n) <= x*10**k): n -= 1
    return n/10**k
I2, I3, W3 = enclosure(2, True), enclosure(3, True), enclosure(3, False)
if len(sys.argv) > 1:
    # wrong thresholds, one step in the last digit above the certified ones
    acc = [2.42 if I2[1]**2*arb('2.42') < 1 else 0, 4.83 if I3[1]**2*arb('4.83') < 1 else 0, 1.98 if 2*W3[1]*arb('1.98') < 1 else 0]
    false = (I2[0]**2*arb('2.42') > 1) and (I3[0]**2*arb('4.83') > 1) and (2*W3[0]*arb('1.98') > 1)
    if not any(acc) and false: print('REFUSED 2.42, 4.83, 1.98: these thresholds are certified to be too large'); sys.exit(1)
    print('RESULT control accepted, this must not happen'); sys.exit(0)
for n, (lo, hi) in (('I_2', I2), ('I_3', I3), ('W_3', W3)): print('%s in [%.9f, %.9f]' % (n, float(lo) - 1e-9, float(hi) + 1e-9))
ok = (I2[1]**2*arb('2.41') < 1) and (I3[1]**2*arb('4.82') < 1) and (2*W3[1]*arb('1.97') < 1)
print('nbar = 1 - I_d r^(1/2) at T = 0, rounded down:')
for d, I in ((2, I2), (3, I3)):
    row = []
    for r in ('0.1', '0.5', '1', '2', '3', '4'):
        x = 1 - I[1]*arb(r).sqrt(); row.append('r=%s: %s' % (r, '%.3f' % down(x, 3) if x > 0 else '-'))
    print('  d=%d ' % d, '  '.join(row))
print('d=3, order for T/E_J below (rounded down):', '  '.join('r=%s: %.3f' % (r, down((1 - I3[1]*arb(r).sqrt())/(2*W3[1]), 3)) for r in ('0', '0.1', '0.5', '1', '2', '3', '4')))
print('coefficients in (1.7), rounded up: %.5f %.5f' % (int(float(I3[1])*1e5 + 1)/1e5, int(float(2*W3[1])*1e5 + 1)/1e5))
print('RESULT thresholds 2.41 (d=2), 4.82 (d=3), 1.97 (d=3, temperature) certified' if ok else 'FAILED'); sys.exit(0 if ok else 1)
