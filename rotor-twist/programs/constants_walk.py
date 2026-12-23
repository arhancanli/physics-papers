# Program B (integers only): the same constants from return probabilities of the simple random walk.
# eps = 2d (1 - lam), lam = mean of cos p_j.  eps^(-1/2) = (2d)^(-1/2) sum_m c_m lam^m with c_m = binom(2m,m)/4^m, 1/eps = (1/2d) sum_m lam^m;
# the mean of lam^(2n) is the return probability P_n after 2n steps, odd powers have mean 0.
# d=2: P_n = c_n^2.   d=3: P_n = c_n T_n, T_n = 9^(-n) t_n, t_n = sum_k binom(n,k)^2 binom(2k,k), (n+1)^2 t_{n+1} = (10n^2+10n+3) t_n - 9 n^2 t_{n-1}.
# Tails: c_n <= (pi (n+1/4))^(-1/2);  T_n <= 3 sqrt(3)/(2 pi (n-2)) (T_n is a sum of squares of trinomial probabilities, at most the largest of them).
# usage: python3 constants_walk.py [control]
import sys
from math import comb, isqrt
from fractions import Fraction as F
S = 10**30; PI = F(314159265358979323846, 10**20)                # PI is slightly smaller than pi
def rup(x): return F(isqrt(int(x*S*S)) + 1, S)                   # upper bound of a square root
def rdn(x): return F(isqrt(int(x*S*S)), S)                       # lower bound
def sums(d, N):
    lo_h = lo_1 = 0; c2 = S*S; c1 = S*S; t0, t1 = 0, 1; m = 0     # scaled integers, rounded down; error counted below
    for n in range(N):
        cn, c2n = F(comb(2*n, n), 4**n) if n < 40 else None, None
        # c_n and c_2n by recursion in fixed point with 60 digits: c_{k+1} = c_k (2k+1)/(2k+2)
        P = (c1*c1//(S*S)) if d == 2 else c1*t1//9**n
        lo_1 += P; lo_h += c2*P//(S*S)
        t0, t1 = t1, ((10*n*n + 10*n + 3)*t1 - 9*n*n*t0)//(n + 1)**2
        c1 = c1*(2*n + 1)//(2*n + 2)
        for k in (2*n, 2*n + 1): c2 = c2*(2*k + 1)//(2*k + 2)
        if cn is not None and abs(F(c1, S*S) - cn*F(2*n + 1, 2*n + 2)) > F(1, 10**50): raise SystemExit('recursion for c_n wrong')
    err = F(N*(4*N + 10), S*S)*4                                 # every fixed-point factor is too small by at most (number of roundings)/S^2
    return F(lo_h, S*S), F(lo_1, S*S), err
def check_t():
    t0, t1 = 0, 1
    for n in range(30):
        if t1 != sum(comb(n, k)**2*comb(2*k, k) for k in range(n + 1)): return False
        t0, t1 = t1, ((10*n*n + 10*n + 3)*t1 - 9*n*n*t0)//(n + 1)**2
    return True
if not check_t(): raise SystemExit('recursion for t_n wrong')
N2, N3 = 3000, 8000
h2, _, e2 = sums(2, N2); h3, w3, e3 = sums(3, N3)
# I_2: c_{2n} P_n <= (2 pi)^(-1/2) pi^(-1) (n+1/8)^(-3/2); convex, so the sum over n >= N is at most 2 (N - 3/8)^(-1/2); from below 2 (N+1/2)^(-1/2)
k = rup(1/(2*PI))/PI
I2_hi = (h2 + e2 + 2*k*rup(1/(F(N2) - F(3, 8))))/2; I2_lo = (h2 + 2*rdn(1/(2*PI*F(1000001, 1000000)))/(PI*F(1000001, 1000000))*rdn(1/(F(N2) + F(1, 2))))/2
# I_3: c_{2n} c_n T_n <= 2^(-1/2) pi^(-1) n^(-1) * 3 sqrt3/(2 pi (n-2)); sum of 1/(n(n-2)) over n >= N is at most 1/(N-5/2)
s6 = rup(F(1, 6)); I3_hi = (h3 + e3 + rup(F(1, 2))*3*rup(F(3))/(2*PI*PI)/(F(N3) - F(5, 2)))*s6; I3_lo = h3*rdn(F(1, 6))
# W_3: c_n T_n <= pi^(-1/2) n^(-1/2) * 3 sqrt3/(2 pi (n-2)) <= const (n-2)^(-3/2); sum at most 2 (N-5/2)^(-1/2)
W3_hi = (w3 + e3 + rup(1/PI)*3*rup(F(3))/(2*PI)*2*rup(1/(F(N3) - F(5, 2))))/6; W3_lo = w3/6
if len(sys.argv) > 1:
    acc = I2_hi**2*F(242, 100) < 1 or I3_hi**2*F(483, 100) < 1 or 2*W3_hi*F(204, 100) < 1
    false = I2_lo**2*F(242, 100) > 1 and I3_lo**2*F(483, 100) > 1 and 2*W3_lo*F(204, 100) > 1
    if false and not acc: print('REFUSED 2.42, 4.83, 2.04: these thresholds are certified to be too large'); sys.exit(1)
    print('RESULT control accepted, this must not happen'); sys.exit(0)
print('I_2 in [%.7f, %.7f]' % (I2_lo - F(1, 10**7), I2_hi + F(1, 10**7))); print('I_3 in [%.7f, %.7f]' % (I3_lo - F(1, 10**7), I3_hi + F(1, 10**7))); print('W_3 in [%.7f, %.7f]' % (W3_lo - F(1, 10**7), W3_hi + F(1, 10**7)))
ok = I2_hi**2*F(241, 100) < 1 and I3_hi**2*F(482, 100) < 1 and 2*W3_hi*F(197, 100) < 1
print('RESULT I_2^-2 > 2.41, I_3^-2 > 4.82, 1/(2 W_3) > 1.97 certified; so U/J < 4.82 (d=2), U/J < 9.64 (d=3)' if ok else 'FAILED'); sys.exit(0 if ok else 1)
