# The same constants a second time: Python integers only, no library, no floating point in any decision.
# Fixed point numbers with 200 binary digits, rounded outwards.  The return probabilities come from the number of closed walks,
#   d = 2: C(2n,n)^2,     d = 3: sum_k C(2n,2k) C(2n-2k,n-k) C(2k,k)^2   (2k steps in the first two directions),
# not from a recurrence as in constants_intervals.py.  Tails as in the paper (Section 8).
import sys
from math import isqrt
from fractions import Fraction as F
B = 200; ONE = 1 << B
PIL, PIH = F(314159265358979, 10**14), F(314159265358980, 10**14)
def dn(x): return (x.numerator << B) // x.denominator
def up(x): return -((-x.numerator << B) // x.denominator)
def rootdn(x): return isqrt(dn(x) << B)                       # sqrt of a rational, below and above
def rootup(x): return isqrt(up(x) << B) + 1
def fr(i): return F(i, ONE)
def dec(x, n=6): k = (x.numerator * 10**n) // x.denominator; return f"{k // 10**n}.{k % 10**n:0{n}d}"

def Y2():
    N, c, lo, hi = 4000, 1, 0, 0                              # c = C(2n,n);  term a_n^3 = c^3 / 64^n
    for n in range(N):
        t = c**3; e = B - 6*n
        d = t << e if e >= 0 else t >> -e
        lo += d; hi += d + 1; c = c*2*(2*n + 1)//(n + 1)
    # tail: between 2 pi^(-3/2) (N+1/2)^(-1/2) and 2 pi^(-3/2) (N-1)^(-1/2)
    tl = 2 / fr(rootup(PIH**3 * (N + F(1, 2)))); th = 2 / fr(rootdn(PIL**3 * (N - 1)))
    return (fr(lo) + tl)/2, (fr(hi) + th)/2
def Y3():
    N, lo, hi, c, six = 3000, 0, 0, 1, 1                      # c = C(2n,n), six = 6^(2n) 4^n = 144^n
    for n in range(N):
        t, w = c, 0                                           # k = 0: C(2n,0) C(2n,n) C(0,0)^2
        for k in range(n + 1):
            w += t
            if k < n:                                         # ratio of consecutive terms
                # C(2n,2k) C(2n-2k,n-k) C(2k,k)^2 = (2n)! (2k)! / ((n-k)!^2 k!^4)
                t = t * ((2*k + 1)*(2*k + 2)*(n - k)**2) // (k + 1)**4
        x = c*w; lo += (x << B)//six; hi += (x << B)//six + 1
        c = c*2*(2*n + 1)//(n + 1); six *= 144
    th = 2 * fr(rootup((3*PIH/16)**3 / PIL)) / (N - 1)
    r6 = (fr(rootdn(F(6))), fr(rootup(F(6))))
    return fr(lo)/r6[1], (fr(hi) + th)/r6[0]
Y = {2: Y2(), 3: Y3()}
print("Y_2 in [%s, %s]" % (dec(Y[2][0], 7), dec(Y[2][1] + F(1, 10**7), 7)), "  Y_3 in [%s, %s]" % (dec(Y[3][0], 7), dec(Y[3][1] + F(1, 10**7), 7)))
ok = True
def J(d, S): return 2*d*S*S + S/2
for d, S, l, u in ((2, F(1, 2), "1.557", "1.558"), (2, F(1), "1.108", "1.109"), (2, F(3, 2), ".8700", ".8701"), (3, F(1, 2), "1.249", "1.250"), (3, F(1), ".9029", ".9031")):
    sq = F(9, 4)*J(d, S)/(S*(S + 1))**2                       # nu^2 = sq Y^2
    good = sq*Y[d][0]**2 >= F(l)**2 and sq*Y[d][1]**2 <= F(u)**2; ok &= good
    print(f"d={d} S={S}: {l} <= nu <= {u}  {'ok' if good else 'FAILED'}")
def power(q, m, k):                                           # upper bound of q^(m / 2^k), 0 < q < 1
    x = up(q)
    for _ in range(k): x = isqrt(x << B) + 1
    r, base = ONE, x
    while m:
        if m & 1: r = (r*base >> B) + 1
        base = (base*base >> B) + 1; m >>= 1
    return fr(r)
for d, S, s, al in ((2, F(3, 2), F(13, 100), ".0165"), (2, F(2), F(32, 100), ".144"), (2, F(5, 2), F(46, 100), ".438"), (2, F(5), F(80, 100), "5.15"),
                    (3, F(1), F(8, 100), ".0039"), (3, F(3, 2), F(29, 100), ".082"), (3, F(2), F(46, 100), ".309"), (3, F(5, 2), F(58, 100), ".727"), (3, F(5), F(85, 100), "6.21")):
    K = 16; m = isqrt(int(F(9*2*d, 16)/J(d, S) * 4**K)) + 1   # p <= m / 2^K;  the gain decreases in p
    pp = F(m, 2**K)
    x = S*(S + 1)/2 * (1 - power(1 - s, m + 2**K, K))/(pp + 1) - F(3, 2)*fr(rootup(J(d, S)))*Y[d][1]*(1 - fr(rootdn(1 - s)))
    good = x >= F(al); ok &= good
    print(f"d={d} S={S}: a >= {dec(x)} (claimed {al})  {'ok' if good else 'FAILED'}")
def J0(d, S): return F(2, 3)*S*(2*d*S + 1)
for d, S, l, u in ((2, F(1), ".9538", ".9539"), (3, F(1), ".7650", ".7652"), (3, F(1, 2), "1.090", "1.092"), (2, F(1, 2), "1.393", "1.394")):
    sq = F(9, 4)*J0(d, S)/(S*(S + 1))**2
    good = sq*Y[d][0]**2 >= F(l)**2 and sq*Y[d][1]**2 <= F(u)**2; ok &= good
    print(f"d={d} S={S}: {l} <= nu_0 <= {u}  {'ok' if good else 'FAILED'}")
HALF = ((2, F(1), ".0112", ".0210"), (2, F(3,2), ".888", "1.27"), (2, F(2), "3.58", "4.66"), (2, F(5,2), "8.38", "10.3"), (2, F(5), "66.1", "74.3"), (3, F(1), ".566", "1.08"), (3, F(3,2), "4.10", "5.99"), (3, F(2), "11.6", "15.3"), (3, F(5,2), "23.5", "29.2"), (3, F(5), "151", "171"))
for d, S, c4, cinf in HALF:                                   # every factor is replaced by its unfavourable end
    x = F(3, 2)*fr(rootup(J0(d, S)))*Y[d][1]/(S*(S + 1)); ulo, uhi = 2 - fr(rootup(F(2))), 2 - fr(rootdn(F(2)))
    k = (1 + x)*(d - 1)*uhi*Y[d][1]/fr(rootdn(J0(d, S))); w = (d - 1)*S*(S + 1)/2*(1 - x)**2
    good = x < 1 and k < F(46, 100) and w*(1 - k)*16*ulo >= F(c4) and w*PIL**2 >= F(cinf); ok &= good
    print(f"half turns d={d} S={S}: kappa_4 <= {dec(k + F(1, 10**4), 4)}, c >= {dec(w*(1 - k)*16*ulo, 5)} (claimed {c4}), large L {dec(w*PIL**2, 5)} (claimed {cinf})  {'ok' if good else 'FAILED'}")
print("RESULT", "ok" if ok else "FAILED"); sys.exit(0 if ok else 1)
