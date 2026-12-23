"""Second route to the constants, without ball arithmetic and without the first program: integer counts of closed walks.
 (1) G_L(q) = sum_{n>=1} p_n q^n with p_n = (closed n-step walks on the torus)/(2d)^n, exact integers, remainder <= q^{N+1}/(1-q), q rational.
 (2) I_d = (2d)^{-1/2} sum_n c_{2n} p_{2n}, c_k = binom(2k,k)/4^k, p_{2n} the return probability on Z^d; remainder from the leading asymptotics (floating point, not a proof)."""
import sys, math
from fractions import Fraction as F
bad = 0
def need(name, cond):
    global bad
    print(("ok      " if cond else "FAILED  ") + name); bad += not cond
def walks(d, L, N):          # number of closed walks of n steps from 0, n = 0..N, on the torus of side L
    one = [[0]*L for _ in range(N+1)]; one[0][0] = 1
    for n in range(N): one[n+1] = [one[n][(x-1) % L]+one[n][(x+1) % L] for x in range(L)]
    c = [one[n][0] for n in range(N+1)]; r = c
    for _ in range(d-1): r = [sum(math.comb(n, k)*r[k]*c[n-k] for k in range(n+1)) for n in range(N+1)]
    return r
def bounds(d, L, q, N=150):
    w = walks(d, L, N); lo = sum((F(w[n], (2*d)**n)*q**n for n in range(1, N+1)), F(0)); return lo, lo+q**(N+1)/(1-q)
for d, q, L, t in ((2, F(3, 4), 4, 15.3), (2, F(3, 4), 8, 14.7), (3, F(6, 7), 4, 19.4), (3, F(6, 7), 8, 18.7)):
    lo, hi = bounds(d, L, q); k = float(q)*math.exp(-float(hi))/(1+float(hi)/2)
    print(f"d={d} L={L}: G in [{float(lo):.10f}, {float(hi):.10f}], 4d/kappa <= {4*d/k:.5f}, 2d/kappa <= {2*d/k:.5f}")
    need(f"4d/kappa < {t}", 4*d/k < t-1e-6)
N = 3000
def lb(n): return math.lgamma(2*n+1)-2*math.lgamma(n+1)-2*n*math.log(2)      # log of binom(2n,n)/4^n
def p3(n):                    # return probability after 2n steps on Z^3: binom(2n,n)/4^n * sum_{j} [multinomial(n; j, k, n-j-k)/3^n]^2 = binom(2n,n)/4^n * 9^{-n} sum_j binom(n,j)^2 binom(2j,j)
    return math.exp(lb(n))*math.fsum(math.exp(2*(math.lgamma(n+1)-math.lgamma(j+1)-math.lgamma(n-j+1))+math.lgamma(2*j+1)-2*math.lgamma(j+1)-2*n*math.log(3)) for j in range(n+1))
s2 = math.fsum(math.exp(lb(2*n)+2*lb(n)) for n in range(N+1)); s2 += 2/(math.pi*math.sqrt(2*math.pi))/math.sqrt(N+.5)
M = 500
s3 = math.fsum(math.exp(lb(2*n))*p3(n) for n in range(M+1)); a = 2*(3/(4*math.pi))**1.5/math.sqrt(2*math.pi); s3 += a/(M+.5)
i2, i3 = s2/2, s3/math.sqrt(6)
print(f"I_2 = {i2:.6f}, I_3 = {i3:.6f} (floating point)")
need("I_2 in (0.64288, 0.64289)", .64288 < i2 < .64289); need("I_3 in (0.45534, 0.45535)", .45534 < i3 < .45535)
need("control: leaving out the remainder of I_2 is noticed", not (.64288 < (s2-2/(math.pi*math.sqrt(2*math.pi))/math.sqrt(N+.5))/2 < .64289))
print("RESULT ok" if bad == 0 else "RESULT failed"); sys.exit(bad != 0)
