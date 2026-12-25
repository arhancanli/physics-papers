# Program B, part 3 (paper, Section 7): F(R) > 0 for p >= 20, written separately from a_large.py. One series parameter t = 1/p, sigma = R/p
# is expanded together with the functions; lists of rationals in z; another way to bound the remainders; another step (theta = 1/2). Usage: b_large.py 11
import sys
from fractions import Fraction as F
from math import comb
J = int(sys.argv[1]) if len(sys.argv) > 1 else 11; P = 20; T = F(1, P)
def pa(a, b, c=F(1)):
    n = max(len(a), len(b)); return [(a[i] if i < len(a) else 0)+c*(b[i] if i < len(b) else 0) for i in range(n)]
def pm(a, b):
    r = [F(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i+j] += x*y
    return r
def ev(a, x):
    s = F(0)
    for c in reversed(a): s = s*x+c
    return s
def der(a): return [F(0), F(0)]+[-i*a[i] for i in range(1, len(a))]                    # -z^2 a'(z)
def down(a, k): assert all(c == 0 for c in a[:k]); return a[k:] or [F(0)]
def quo(a):                                                                            # a/(1-2z) exactly
    r = []; c = F(0)
    for x in a: c = x+2*c; r.append(c)
    assert r[-1] == 0; return r[:-1] or [F(0)]
half = F(1, 2)
def two_x(a): return pa(down(pm([F(2)], a), 1), a, F(-2))                             # 2(1/z-1) a
X, Y, tau, n, M = [[F(0), F(1)]], [[F(0), F(-1)]], {1: None}, [], []                    # u_0 = z (sigma=2 at order 0), v_0 = -z
def cv(u, k): 
    s = [F(0)]
    for a in range(len(u)):
        if 0 <= k-a < len(u): s = pa(s, pm(u[a], u[k-a]))
    return s
for j in range(J+1):
    # Y: (1-eta^2)(v_j' + cv_j + 2 v_{j+1}) - 2 eta v_j - n_j = 0, 1-eta^2 = (2z-1)/z^2
    nj = -2*ev(Y[j], half); n.append(nj)
    # X: (xi^2-1)(u_j' + cv_j - 2u_{j+1}) + 2 xi u_j - 2 tau_{j+1} xi - M_j = 0 with M_j = -n_j
    tj = ev(X[j], half)+nj/2; tau[j+1] = tj; M.append(-nj)
    if j == J: break
    rhsY = pa([nj], two_x(Y[j])); Y.append(pm([half], pa(quo(pm([F(0), F(0), F(-1)], rhsY)), pa(der(Y[j]), cv(Y, j)), F(-1))))
    rx = pa(pa(two_x(X[j]), [2*tj, F(0)]), [-M[j]])                                    # -2 tau xi = -2 tau/z + 2 tau: the 1/z term is kept apart
    # multiply by z^2/(1-2z): z^2*rx - 2 tau z
    X.append(pm([half], pa(pa(der(X[j]), cv(X, j)), quo(pa(pm([F(0), F(0), F(1)], rx), [F(0), -2*tj])))))
# R_a(t)/p = 2 - sum_{i<=J} tau_i t^i. Remainders, order by order (order J: tau_{J+1} is not used, M_J is not used)
remX = {J: pa(down(pm([F(1), F(-2)], pa(der(X[J]), cv(X, J))), 2), two_x(X[J]))}
remY = {J: pa(down(pm([F(-1), F(2)], pa(der(Y[J]), cv(Y, J))), 2), two_x(Y[J]), F(-1))}
for k in range(J+1, 2*J+1): remX[k] = down(pm([F(1), F(-2)], cv(X, k)), 2); remY[k] = down(pm([F(-1), F(2)], cv(Y, k)), 2)
def sup(a, lo, hi, parts):
    best = F(0)
    for i in range(parts):
        l = lo+(hi-lo)*F(i, parts); h = lo+(hi-lo)*F(i+1, parts); c, r = (l+h)/2, (h-l)/2
        s = [sum(a[m]*comb(m, k)*c**(m-k) for m in range(k, len(a)) if a[m]) for k in range(len(a))]
        best = max(best, sum(abs(s[k])*r**k for k in range(len(a))))
    return best
tot = lambda rem, lo, hi, parts: sum(sup(a, lo, hi, parts)*T**(k-J) for k, a in rem.items())
eX = tot(remX, F(0), half, 6); eYn = tot(remY, half, F(1)/F(16, 10), 6); eYs = tot(remY, half, F(1), 12)
E = F(27182818, 10**7); pm1 = F(P)-F(105, 100)
weight = F(1010, 400)/(F(4, 100)*pm1)/E**int(F(7, 10)*pm1)                             # eta < .6 against .95 < eta < .97
expo = F(22)*F(P)**(J+2)/E**38                                                          # 22 p^2 exp(-1.94 p) p^J, decreasing for 1.94 p > J+2
small = max(sum(sup(v[k], lo, hi, 4)*T**k for k in range(1, J+1)) for v, lo, hi in ((X, F(0), half), (Y, half, F(1))))
assert small < F(3, 100) and eYs*T**J < F(1, 10**5) and J+2 < 38
C = (eX+eYn+weight*eYs+expo)/2                                                          # |R(p)-R_a(p)| <= C t^J
# R_a = 2/t - tau_1 - tau_2 t - ...;  S(t) = (4/t^2 - R_a) R_a'(q) - 2 R_a, R_a'(q) = t + sum_{i>=2} tau_i (i-1)/2 t^(i+1), all times t^2 or t to clear powers
Ra = [F(2)]+[-tau[i] for i in range(1, J+1)]                                             # t R_a
dR = [F(0), F(1), F(0)]+[tau[i]*(i-1)/2 for i in range(2, J+1)]                          # R_a'(q), index = power of t
S = pa(pm(pa([F(4)], pm([F(0), F(1)], Ra), F(-1)), dR), pm([F(0), F(2)], Ra), F(-1))     # t^2 S
assert all(c == 0 for c in S[:5]) and S[5] == F(9, 4)
th = half; Bq = half*(1+sum(abs(tau[i])*(i-1)*(i+1)/2*T**i for i in range(2, J+1)))      # |R_a''(q)| <= Bq t^3
lead = S[5]-sum(abs(S[k])*T**(k-5) for k in range(6, len(S)))
loss = 2*th*Bq+8*C*T**(J-7)/th+C*T**(J-3)*(sum(abs(c)*T**k for k, c in enumerate(dR))+2)
Rmax = sum(abs(c)*T**k for k, c in enumerate(Ra))*P-2*tau[1]+C*T**J                      # tau_1 = 1 counted with its sign
g = lambda x: '%.5g' % float(x)
print('tau', [str(tau[i]) for i in range(1, 7)], 'n', [str(x) for x in n[:5]])
print('small', g(small), 'eX', g(eX), 'eY near', g(eYn), 'eY all', g(eYs), 'expo', g(expo), 'C', g(C), 'lead', g(lead), 'loss', g(loss))
print('RESULT B tail F > 0 for all R >= %.6f: %s margin %s' % (float(Rmax), 'OK' if lead > loss and tau[1] == 1 else 'FAIL', g(lead-loss)))
