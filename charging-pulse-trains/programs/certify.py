"""Interval proof (mpmath.iv, outward rounding) of the two one-variable inequalities of the paper.
(i)  h(x) = (x-u)(x+2)/x^2 <= 1.1393516 on [1/2,20], u = 1-exp(-x);   (ii) G(x) = u^2 x/((x-u)(12-u x/4)) <= 0.1172 on [1/2,4.62].
The same program must refuse 1.13935 and 0.1170."""
from mpmath import iv, mpf
iv.dps = 30
E = lambda X: iv.exp(-X)
h = lambda X: 1+1/X-2/X**2+(1/X+2/X**2)*E(X)
dh = lambda X: -1/X**2+4/X**3-E(X)*(1/X+3/X**2+4/X**3)
def G(X): u = 1-E(X); return u*u*X/((X-u)*(12-u*X/4))
def H(X): m = iv.mpf((X.a+X.b)/2); return h(m)+dh(X)*(X-m)                 # mean value form
def cover(f, a, b, bound):
    st = [(mpf(a), mpf(b))]; n = 0; bound = iv.mpf(bound).a
    while st:
        p, q = st.pop(); n += 1
        if (f(iv.mpf([p, q])).b <= bound) is True: continue
        if q-p < mpf(10)**-9: return None, p
        st += [(p, (p+q)/2), ((p+q)/2, q)]
    return n, None
bad = 0
for name, f, a, b, c, want in [("(i)", H, "0.5", "20", "1.1393516", 1), ("(ii)", G, "0.5", "4.62", "0.1172", 1), ("(i)", H, "0.5", "20", "1.13935", 0), ("(ii)", G, "0.5", "4.62", "0.1170", 0)]:
    n, p = cover(f, a, b, c); good = bool(n) == bool(want); bad += not good
    print("ok " if good else "BROKEN", name, "bound", c, "certified with %d intervals" % n if n else "refused near x = %.5f (must fail)" % float(p))
print("RESULT ALL PASSED" if not bad else "RESULT BROKEN")
