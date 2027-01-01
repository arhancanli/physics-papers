# Second proof of the two thresholds of Lemma 3: other formula, other arithmetic (Python standard library only, decimal, outward rounding).
# With x = 2t-1, phi(x) = int_0^L e^{-xu} du, c = 1-e^{-L}, p = L/r, L = ln(1+r):   R(t) <= 1  <=>  K(x) = c e^{(x-1)p} - P(x) phi(x) >= 0, x > -1,
# P = (x+1)^2/4 for claim A (flat), P = (x+1)(x+3)^2/32 for claim B (any shape).  K(1) = K'(1) = 0 exactly.  No logarithm of R and no quotient is used.
import decimal as d, sys
D = d.Decimal; N = 45
lo = d.Context(prec=N, rounding=d.ROUND_FLOOR); hi = d.Context(prec=N, rounding=d.ROUND_CEILING)
class I:                                     # closed interval [a,b]
    def __init__(s, a, b=None): s.a = D(a); s.b = D(a if b is None else b)
    def __add__(s, o): o = I.of(o); return I(lo.add(s.a, o.a), hi.add(s.b, o.b))
    def __neg__(s): return I(s.b.copy_negate(), s.a.copy_negate())
    def __sub__(s, o): return s+(-I.of(o))
    def __mul__(s, o):
        o = I.of(o); q = [(x, y) for x in (s.a, s.b) for y in (o.a, o.b)]
        return I(min(lo.multiply(*z) for z in q), max(hi.multiply(*z) for z in q))
    def __truediv__(s, o):
        o = I.of(o); assert o.a > 0 or o.b < 0
        q = [(x, y) for x in (s.a, s.b) for y in (o.a, o.b)]; return I(min(lo.divide(*z) for z in q), max(hi.divide(*z) for z in q))
    __radd__ = __add__
    def __rmul__(s, o): return s*o
    def __rsub__(s, o): return I.of(o)-s
    @staticmethod
    def of(x): return x if isinstance(x, I) else I(x)
def fn(name, x): return I(lo.next_minus(getattr(lo, name)(x.a)), hi.next_plus(getattr(hi, name)(x.b)))     # exp and ln are rounded correctly by decimal; one more unit outward
exp = lambda x: fn('exp', x); ln = lambda x: fn('ln', x)
def check(r, shape, limit=400000):
    r = I(r); L = ln(r+1); p = L/r; c = 1-exp(-L)
    def P(x): return (x+1)*(x+3)*(x+3)/32 if shape else (x+1)*(x+1)/4
    def P1(x): return (x+3)*(3*x+5)/32 if shape else (x+1)/2
    def P2(x): return (6*x+14)/32 if shape else I('0.5')
    memo = {}
    def parts(v):                            # E, phi, int u e^{-xu}, int u^2 e^{-xu} at the point v (not 0); the last three fall with x
        if v not in memo:
            x = I(v); y = x*L; e = exp(-y); memo[v] = (c*exp((x-1)*p), (1-e)/x, (1-e*(y+1))/(x*x), (2-e*(y*y+2*y+2))/(x*x*x))
        return memo[v]
    def K(v): E, f, g, h = parts(v); x = I(v); return E-P(x)*f, p*E-P1(x)*f+P(x)*g
    def low2(a, b):                          # lower bound of K'' on [a,b]: every factor is positive and monotone
        A, B, x, y = parts(a), parts(b), I(a), I(b); return (p*p*A[0]-P2(y)*A[1]+2*P1(x)*B[2]-P(y)*A[3]).a
    X = D('103.37')                          # far end: E/(P/x) grows for x > 2/p and phi < 1/x
    if not (X > (I(2)/p).b and (parts(X)[0]-P(I(X))/I(X)).a > 0): return False, 'far end'
    near = D('0.02'); n = 0; worst = (D(9), 0)
    st = [(1-near+near*i/10, 1-near+near*(i+1)/10, True) for i in range(20)]+[(D(-1), 1-near, False), (1+near, X, False)]
    while st:
        a, b, conv = st.pop(); n += 1
        if n > limit: return False, 'undecided near x = %.5f' % a
        if conv:                             # K(1) = K'(1) = 0 and K'' > 0
            if low2(a, b) > 0: continue
        else:
            m = (a+b)/2; w = b-m; k, k1 = K(m)
            if k.b < 0: return False, 'K < 0 at t = %.5f, K = %.2e' % ((m+1)/2, k.b)
            q = min(low2(a, b), D(0)); bound = (k-I(w)*max(abs(k1.a), abs(k1.b))+I(w)*I(w)*I(q)/2).a
            if bound > 0:
                if abs(m-1) > D('0.3') and k.a < worst[0]: worst = (k.a, (m+1)/2)
                continue
        if b-a < D('1e-9'): return False, 'undecided at x = %.9f' % a
        m = (a+b)/2; st += [(m, b, conv), (a, m, conv)]
    return True, 'pieces %d, smallest K away from t = 1: %.2e at t = %.3f' % (n, *worst)
if __name__ == '__main__':
    d.getcontext().prec = N; good = True
    for shape, rows in ((0, (('16.387', True), ('16.3873', True), ('16.3874', False), ('16.388', False))), (1, (('9.067', True), ('9.0675', True), ('9.0676', False), ('9.068', False)))):
        for r, want in rows:
            got = check(r, shape); good &= got[0] == want; print('claim', 'AB'[shape], 'r =', r, got, flush=True)
    print('SECOND PROOF: both thresholds confirmed, all four controls refused' if good else 'SECOND PROOF FAILED'); sys.exit(0 if good else 1)
