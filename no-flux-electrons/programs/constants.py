# Interval arithmetic (python-flint): Watson's constant beta, j(alpha), nu(alpha), a_1(alpha) of the explicit form, and the constants of model B.
# usage: constants.py [control]     The control claims nu(1) < 1 and must be refused.
import sys
from flint import arb, ctx
ctx.prec = 200
ok = True
def certify(text, value):
    global ok
    print(('CERTIFIED ' if value else 'REFUSED   ')+text); ok = ok and value
def show(x): return x.str(10, radius=True)
g = lambda n: (arb(n)/24).gamma()
beta = arb(6).sqrt()/(32*arb.pi()**3)*g(1)*g(5)*g(7)*g(11)/6            # G. N. Watson 1939: mean of 1/(1-(cos+cos+cos)/3), divided by 6
certify('beta = %s, below 0.2527311' % show(beta), beta < arb('0.2527311') and beta > arb('0.2527310'))
def j(al):
    v = [al+(al*al*(2*m+1)**2+12-m*(m+1)).sqrt() for m in range(3)]
    return max(v, key=lambda x: float(x.mid()))                          # the maximum is attained by one of the three; the others are checked to be smaller
def j_checked(al):
    x = j(al); certify('j(%s) = %s is the largest of three' % (al.str(6, radius=False), show(x)), all((al+(al*al*(2*m+1)**2+12-m*(m+1)).sqrt()) <= x or m == i for i in [next(i for i in range(3) if (al+(al*al*(2*i+1)**2+12-i*(i+1)).sqrt()).overlaps(x))] for m in range(3)))
    return x
def a1(jj, nu):                                                          # lower bound: the integral at one explicit Y
    k = (6/jj).sqrt(); y = arb(float(((1-nu)/(1+k*nu)).mid()))
    return ((1+k)*(1+k*y).log()/(k*k)-y/k)-nu*y
if sys.argv[1:] == ['control']:
    x = j_checked(arb(1)); nu = (beta*x).sqrt(); certify('nu(1) = %s < 1' % show(nu), nu < 1)
else:
    for al, low in ((arb(0), '9.1e-4'), (arb(1)/9, '5.3e-4')):
        x = j_checked(al); nu = (beta*x).sqrt(); a = a1(x, nu)
        certify('nu = %s < 1' % show(nu), nu < 1); certify('a_1 >= %s >= %s' % (show(a), low), a >= arb(low))
    x = j_checked(arb('0.46')); certify('nu(0.46) = %s < 1' % show((beta*x).sqrt()), beta*x < 1)
    for (t, J, U, V), low in ((('0', '1', '1', '0'), '9.1e-4'), (('0.1', '1', '20', '0'), '5.2e-4'), (('1', '1', '1000', '0'), '5.7e-4'), (('1', '1', '400', '0.02'), '1.3e-4')):
        t, J, U, V = map(arb, (t, J, U, V)); js = j(2*V/J)+96*t*t/(U*J); us = 1/(1+384*t*t/(U*U)); nu = (beta*js).sqrt()/us
        a = us*a1(js, nu); certify('model B (t,J,U,V) = (%s): nu_* = %s < 1, a_E/J >= %s >= %s' % (', '.join(z.str(4, radius=False) for z in (t, J, U, V)), show(nu), show(a), low), nu < 1 and a >= arb(low))
print('RESULT', 'ok' if ok else 'refused'); sys.exit(0 if ok else 1)
