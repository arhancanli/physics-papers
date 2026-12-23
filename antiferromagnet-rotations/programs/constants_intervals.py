# Constants of the paper by interval arithmetic (mpmath.iv).  Proves Lemma 8.1 and the entries of Table 1.
# Y_d = (2d)^(-1/2) sum_n a_n p_{2n},  a_n = C(2n,n)/4^n,  p_{2n} = return probability of the simple random walk on Z^d.
#   d = 2: p_{2n} = a_n^2;  tail between the sums over n >= N of (pi (n+1/2))^(-3/2) and (pi n)^(-3/2).
#   d = 3: p_{2n} = C(2n,n) b_n / 36^n,  (n+1)^2 b_{n+1} = (10 n^2 + 10 n + 3) b_n - 9 n^2 b_{n-1},  b_0 = 1, b_1 = 3;
#          0 <= tail <= 2 (3 pi/16)^(3/2) pi^(-1/2) / (N-1).
import sys
from math import comb
from fractions import Fraction as F
import mpmath
from mpmath import iv
iv.dps = 30
one = iv.mpf(1)
def q(x): return iv.mpf(x.numerator) / x.denominator
def show(x, n=7): return "[" + mpmath.nstr(mpmath.mpf(x.a), n) + ", " + mpmath.nstr(mpmath.mpf(x.b), n) + "]"

N = 20000
a, s = one, iv.mpf(0)
for n in range(N):
    s += a**3
    a = a * (2*n + 1) / (2*n + 2)
lo = 2 / (iv.pi**1.5 * iv.sqrt(iv.mpf(N) + one/2))
hi = 2 / (iv.pi**1.5 * iv.sqrt(iv.mpf(N) - 1))
Y2 = (s + iv.mpf([lo.a, hi.b])) / 2

b = [1, 3]
for n in range(1, 30): b.append(((10*n*n + 10*n + 3)*b[n] - 9*n*n*b[n-1]) // (n+1)**2)
assert all(b[n] == sum(comb(n, k)**2 * comb(2*k, k) for k in range(n+1)) for n in range(30))
def wide(p):                       # interval around a big integer
    k = max(p.bit_length() - 140, 0)
    return iv.mpf([p >> k, (p >> k) + (1 if k else 0)]) * iv.mpf(2)**k
N = 6000
prev, cur, c, s, nine = 0, 1, 1, iv.mpf(0), one
for n in range(N):
    s += wide(c*c*cur) * iv.mpf(2)**(-4*n) * nine
    nine = nine / 9
    prev, cur = cur, ((10*n*n + 10*n + 3)*cur - 9*n*n*prev) // (n+1)**2
    c = c*2*(2*n + 1) // (n+1)
tail = 2 * (3*iv.pi/16)**1.5 / iv.sqrt(iv.pi) / (N - 1)
Y3 = (s + iv.mpf([0, tail.b])) / iv.sqrt(iv.mpf(6))
Y = {2: Y2, 3: Y3}
print("Y_2 in", show(Y2), "  Y_3 in", show(Y3))
ok = Y2.b < 0.696602 and Y3.b < 0.472253 and Y2.a > 0.69660 and Y3.a > 0.47221

def nu(d, S): j = 2*d*S*S + S/2; return iv.mpf(3)/2 * iv.sqrt(q(j)) * Y[d] / q(S*(S+1))
def bracket(d, S, s):              # the braces in the definition of a(S,d) at the point s
    j = iv.sqrt(q(2*d*S*S + S/2)); p = 3*iv.sqrt(iv.mpf(2*d)) / (4*j); r = q(1 - s)
    return q(S*(S+1))/2 * (1 - iv.exp((p+1)*iv.log(r))) / (p+1) - iv.mpf(3)/2 * j * Y[d] * (1 - iv.sqrt(r))
# (d, S, lower, upper) for nu
for d, S, l, u in ((2, F(1,2), "1.557", "1.558"), (2, F(1), "1.108", "1.109"), (2, F(3,2), ".8700", ".8701"), (3, F(1,2), "1.249", "1.250"), (3, F(1), ".9029", ".9031")):
    x = nu(d, S); good = x.a >= mpmath.mpf(l) and x.b <= mpmath.mpf(u); ok &= bool(good)
    print(f"d={d} S={S}: nu in {show(x)}  claimed {l} to {u}  {'ok' if good else 'FAILED'}")
# (d, S, point s, claimed lower bound of a)
for d, S, s, al in ((2, F(3,2), F(13,100), ".0165"), (2, F(2), F(32,100), ".144"), (2, F(5,2), F(46,100), ".438"), (2, F(5), F(80,100), "5.15"),
                    (3, F(1), F(8,100), ".0039"), (3, F(3,2), F(29,100), ".082"), (3, F(2), F(46,100), ".309"), (3, F(5,2), F(58,100), ".727"), (3, F(5), F(85,100), "6.21")):
    x = bracket(d, S, s); good = x.a >= mpmath.mpf(al); ok &= bool(good)
    print(f"d={d} S={S}: a >= {mpmath.nstr(mpmath.mpf(x.a),6)} (claimed {al})  {'ok' if good else 'FAILED'}")
# Theorem 1.1: nu_0, kappa_4 (for L = 4), the bound at L = 4 divided by 4^(d-2), and its limit for large L
def nu0(d, S): return iv.mpf(3)/2 * iv.sqrt(q(F(2,3)*S*(2*d*S + 1))) * Y[d] / q(S*(S+1))
for d, S, l, u in ((2, F(1), ".9538", ".9539"), (3, F(1), ".7650", ".7652"), (3, F(1,2), "1.090", "1.092"), (2, F(1,2), "1.393", "1.394")):
    x = nu0(d, S); good = x.a >= mpmath.mpf(l) and x.b <= mpmath.mpf(u); ok &= bool(good)
    print(f"d={d} S={S}: nu_0 in {show(x)}  claimed {l} to {u}  {'ok' if good else 'FAILED'}")
HALF = ((2, F(1), ".0112", ".0210"), (2, F(3,2), ".888", "1.27"), (2, F(2), "3.58", "4.66"), (2, F(5,2), "8.38", "10.3"), (2, F(5), "66.1", "74.3"), (3, F(1), ".566", "1.08"), (3, F(3,2), "4.10", "5.99"), (3, F(2), "11.6", "15.3"), (3, F(5,2), "23.5", "29.2"), (3, F(5), "151", "171"))
for d, S, c4, cinf in HALF:
    x = nu0(d, S); u = 2 - iv.sqrt(iv.mpf(2)); k = (1 + x)*(d-1)*u*Y[d]/iv.sqrt(q(F(2,3)*S*(2*d*S + 1))); w = (d-1)*q(S*(S+1))/2*(1 - x)**2
    a4, ai = w*(1 - k)*16*u, w*iv.pi**2; good = k.b < 0.46 and a4.a >= mpmath.mpf(c4) and ai.a >= mpmath.mpf(cinf); ok &= bool(good)
    print(f"half turns d={d} S={S}: kappa_4 <= {mpmath.nstr(mpmath.mpf(k.b),4)}, c >= {mpmath.nstr(mpmath.mpf(a4.a),5)} (claimed {c4}), large L {mpmath.nstr(mpmath.mpf(ai.a),5)} (claimed {cinf})  {'ok' if good else 'FAILED'}")
print("RESULT", "ok" if ok else "FAILED"); sys.exit(0 if ok else 1)
