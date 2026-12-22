# Constants of the insulator theorem, program A (ball arithmetic, Arb).
# (i)  c_* <= 1.1236, where c_* = INT_0^oo sup_{l>=1} max(f_l, f_l^2) dx, f_l(x) = A_l exp(-l^2 x),
#      A_1 = 1, A_2 = 3/2, A_3 = 2, A_l = sqrt((l+2)/2) for l >= 4 ;
# (ii) one particle per site: a vector X with X > Phi(X) + 9e-5 (the system of equations is typed in from the paper).
# usage: insulator_ball.py [control]
import sys
from flint import arb, ctx
ctx.prec = 80
LM = 300; x0 = arb('0.0001'); two = arb(2)
def largest(v):
    m = v[0]
    for t in v[1:]: m = m.max(t)
    return m
def step_integral(f, a, X, ratio):        # upper sum of a decreasing function on [a, X']
    S = arb(0); x = arb(a)
    while x < X: y = x*ratio; S += f(x)*(y-x); x = y
    return S, x
def pair(A, z): return largest([A*(-z).exp(), A*A*(-2*z).exp()])

def c_star():
    # sup over l>=4 with l^2 x < 80; the other l < LM are below exp(-77) and covered by the first entry; the last entry
    # covers l >= LM because ((l+2)/2)exp(-l^2 x) decreases in l there
    def sup(x):
        return largest([(-x).exp(), pair(arb('1.5'), 4*x), pair(two, 9*x)]
                       + [pair((arb(l+2)/2).sqrt(), l*l*x) for l in range(4, LM) if l*l*float(x) < 80]
                       + [arb(LM+2)/2*(-(LM*LM)*x).exp()])
    S, xe = step_integral(sup, x0, arb(14), arb('1.002'))
    # on (0,x0): l<=3 gives at most 4; l>=4 gives at most sup_l (3/4) l exp(-2 l^2 x) <= (3/8) (e x)^(-1/2)
    return 4*x0 + arb('0.75')*(x0/arb(1).exp()).sqrt() + S + (-xe).exp()

def supersolution(U, neighbours, lam, s, b, c):
    U, lam, s, b, c = map(arb, (U, lam, s, b, c)); sl = lam.sqrt(); h = arb(1)/2
    def J(A, e): return A/e if A <= 1 else (A*A+1)/(2*e)                 # INT max(f,f^2), f = A exp(-e t)
    # class H: gaps with four or more bosons, l = n-1 >= 3, energy U(l^2/2 - s l)
    aH = largest([two/sl/c, (arb(5)/lam).sqrt().sqrt()])**2; e = lambda l: h*l*l - s*l
    def supH(y):
        return largest([pair(aH, e(3)*y)] + [pair((arb(l+2)/lam).sqrt(), e(l)*y) for l in range(4, LM) if l*l*float(y) < 160]
                       + [arb(LM+2)/lam*(-(h*LM*LM)*y).exp(), (-arb(70)).exp()])
    T, ye = step_integral(supH, x0, arb(8), arb('1.003'))
    JH = (aH*aH*x0 + arb('1.5')/lam*(2*x0/arb(1).exp()).sqrt() + T + 2*aH*(-e(3)*ye).exp()/e(3) + arb('1e-20'))/U
    e0, e2, e3 = U*(h+s), U*(h-s), U*(2-2*s)
    a0 = 1/sl; a2l, a2u = arb(2).sqrt()/sl, b; a3l, a3u = arb(3).sqrt()/sl/b, c
    def Phi(X):
        X0, X2l, X2u, X3l, X3u, XH = X
        O = 1 + X0 + X2l + X2u + X3l + X2u*X3l + X3u + X3u*XH + 2*XH + XH*XH; f = neighbours*lam*O
        return [f*J(a0*a0, e0),
                f*(J(a2l*a2l, e2) + J(a2l*a2u, e2)*(1+X3l)), f*(J(a2u*a2l, e2) + J(a2u*a2u, e2)*(1+X3l)),
                f*(J(a3l*a3l, e3)*(1+X2u) + J(a3l*a3u, e3)*(1+XH)), f*(J(a3u*a3l, e3)*(1+X2u) + J(a3u*a3u, e3)*(1+XH)),
                f*2*JH*(1+XH+X3u)]
    X = [arb(0)]*6
    for _ in range(4000):
        X = [arb(float(t.mid())) + arb('1e-4') for t in Phi(X)]
        if float(X[1].mid()) > 50: return False, None, JH*U
    X = [t + arb('1e-7') for t in X]
    return all(y + arb('0.9e-4') < x for x, y in zip(X, Phi(X))), [float(x) for x in X], JH*U

if __name__ == '__main__':
    P = ('0.87', '-0.31', '1.177', '1.3817')
    if 'control' in sys.argv[1:]:
        r = supersolution('205', 6, *P); print('U = 205, d = 3:', 'supersolution' if r[0] else 'no supersolution found')
        print('CONTROL ACCEPTED' if r[0] else 'REFUSED'); sys.exit(0 if r[0] else 1)
    c = c_star(); ok = bool(c < arb('1.1236')) and bool(54*c < 61); print('c_* <= %.4f' % (float(c.upper())+5e-5), ' 54 c_* < 61:', bool(54*c < 61))
    for U, nb in (('220', 6), ('147', 4)):
        r = supersolution(U, nb, *P); ok &= r[0]
        print('U =', U, ' d =', nb//2, 'supersolution' if r[0] else 'none', ' '.join('%.4f' % x for x in r[1]), ' U*J_H <= %.4f' % (float(r[2].upper())+5e-5))
    print('RESULT insulator_ball', 'c_* and both systems certified' if ok else 'FAILED'); sys.exit(0 if ok else 1)
