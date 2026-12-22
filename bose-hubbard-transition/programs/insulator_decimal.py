# Constants of the insulator theorem, program B (decimal and rational arithmetic, no common code with insulator_ball.py).
# The system of equations is generated from the list of possible one-site steps, not typed in.
# usage: insulator_decimal.py [control]
import sys
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from math import isqrt
getcontext().prec = 30
G = D(1) + D(10)**-20                                   # every rounding error is below this factor
LM = 120; x0 = D('0.001')
def E(z): return (-z).exp()*G
def rt(q): q = F(q); n = 10**24; return F(isqrt(q.numerator*n*n//q.denominator)+1, n)     # upper bound of a root
def dec(q): q = F(q); return D(q.numerator)/D(q.denominator)*G
def upper_sum(f, a, X, n):                              # decreasing f, grid uniform in sqrt(x)
    a, b = a.sqrt(), X.sqrt(); S = D(0)
    for i in range(n):
        u = a+(b-a)*i/n; v = a+(b-a)*(i+1)/n; S += f(u*u)*(v*v-u*u)
    return S*G
def top(As, es, x):
    m = D(0)
    for A, e in zip(As, es):
        z = e*x
        if z < 60: t = A*E(z); m = max(m, t, t*t)
    return m

def c_star():
    As = [D(1), D('1.5'), D(2)] + [(D(l+2)/2).sqrt()*G for l in range(4, LM)]; es = [D(l*l) for l in range(1, LM)]
    f = lambda x: max(top(As, es, x), D(LM+2)/2*E(D(LM*LM)*x))
    return 4*x0 + D('0.75')*(x0/D(1).exp()).sqrt()*G + upper_sum(f, x0, D(16), 4000) + E(D(16))

def build(U, neighbours, lam, s, b, c):
    U, lam, s, b, c = map(F, (U, lam, s, b, c)); isl = rt(1/lam)
    # one-site steps n <-> n+1 : (gap below or None, gap above or None, factor given to the gap below, to the gap above)
    steps = [(0, None, isl, None), (None, 2, None, rt(2)*isl), (2, 3, b, rt(3)*isl/b), (3, 4, c, rt(4)*isl/c), (4, 4, None, None)]
    al = {}
    for lo, hi, x, y in steps[:4]:
        if lo is not None: al[lo, 'up'] = x             # this end of the gap is a step upwards
        if hi is not None: al[hi, 'low'] = y
    en = {0: U*(F(1, 2)+s), 2: U*(F(1, 2)-s), 3: U*(2-2*s)}
    aH = max(al[4, 'low'], rt(rt(5/lam)))**2            # class H: four or more bosons, l = n-1 >= 3
    A = [dec(aH)] + [dec(rt(F(l+2)/lam)) for l in range(4, LM)]; e = [dec(F(l*l, 2)-s*l)/G/G for l in range(3, LM)]
    f = lambda y: max(top(A, e, y), dec(F(LM+2)/lam)*E(D(LM*LM)*y/2), D(10)**-20)
    JH = dec(aH)**2*x0 + dec(F(3, 2)/lam)*(2*x0/D(1).exp()).sqrt()*G + upper_sum(f, x0, D(9), 3000) + 2*dec(aH)*E(e[0]*9)/e[0] + D(10)**-12
    JH = F(JH)/U
    def J(A, e): return A/e if A <= 1 else (A*A+1)/(2*e)
    keys = [(0, 'up'), (2, 'low'), (2, 'up'), (3, 'low'), (3, 'up'), (4, 'any')]
    key = lambda g, side: (4, 'any') if g == 4 else (g, side)
    def Phi(X):
        O = 1; single = set(); Y = {}
        for lo, hi, _, _ in steps:                      # the step at the neighbouring site
            if lo is not None: single.add(('below',)+key(lo, 'up'))
            if hi is not None: single.add(('above',)+key(hi, 'low'))
            if lo is not None and hi is not None: O += X[key(lo, 'up')]*X[key(hi, 'low')]
        O += sum(X[t[1:]] for t in single)
        for g, near in keys:
            tot = 0
            if g == 4: tot = 2*JH*(1+X[4, 'any']+X[3, 'up'])
            else:
                for lo, hi, _, _ in steps[:4]:          # the step at the far end of the gap
                    if lo == g: tot += J(al[g, near]*al[g, 'up'], en[g])*(1+(X[key(hi, 'low')] if hi is not None else 0))
                    if hi == g: tot += J(al[g, near]*al[g, 'low'], en[g])*(1+(X[key(lo, 'up')] if lo is not None else 0))
            Y[g, near] = neighbours*lam*O*tot
        return Y
    return Phi, keys, float(JH*U)

def supersolution(U, neighbours):
    Phi, keys, jh = build(U, neighbours, '0.87', '-0.31', '1.177', '1.3817'); X = {t: F(0) for t in keys}
    for _ in range(3000):
        X = {t: F(int(v*10**15)+1, 10**15) + F(1, 10**4) for t, v in Phi(X).items()}
        if max(X.values()) > 50: return False, None, jh
    X = {t: v+F(1, 10**7) for t, v in X.items()}; Y = Phi(X)
    return all(Y[t]+F(9, 10**5) < X[t] for t in keys), [float(X[t]) for t in keys], jh

if __name__ == '__main__':
    if 'control' in sys.argv[1:]:
        r = supersolution(205, 6); print('U = 205, d = 3:', 'supersolution' if r[0] else 'no supersolution found')
        print('CONTROL ACCEPTED' if r[0] else 'REFUSED'); sys.exit(0 if r[0] else 1)
    c = c_star(); ok = c < D('1.1236') and 54*c < 61; print('c_* <= %.4f' % (float(c)+5e-5), ' 54 c_* < 61:', 54*c < 61)
    for U, nb in ((220, 6), (147, 4)):
        r = supersolution(U, nb); ok &= r[0]
        print('U =', U, ' d =', nb//2, 'supersolution' if r[0] else 'none', ' '.join('%.4f' % x for x in r[1]), ' U*J_H <= %.4f' % (r[2]+5e-5))
    print('RESULT insulator_decimal', 'c_* and both systems certified' if ok else 'FAILED'); sys.exit(0 if ok else 1)
