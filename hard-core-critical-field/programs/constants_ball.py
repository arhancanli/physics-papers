# Program 1 for Proposition 2.4: ball arithmetic (python-flint, Arb).  usage: constants_ball.py [control]
# nu_3 = 12^(1/4) 6^(-1/2) sum_n a_n p_2n,  a_n = C(2n,n)/4^n,  p_2n = probability that the simple random walk on Z^3 is back after 2n steps.
# Number of closed walks of 2n steps = (2n)! [u^n] (sum_k u^k/(k!)^2)^3 : a product of power series.  Watson's constant W = sum_n p_2n from Gamma functions.
# Tail: a_n decreases, so 0 <= sum_{n>=N} a_n p_2n <= a_N (W - sum_{n<N} p_2n).  a_3 is bounded below by the integral at the single point s = 0.1127.
import sys, resource
from flint import arb, acb, arb_poly, ctx
ctx.prec = 600
N = 6000
half = [arb(1)]
for k in range(1, N): half.append(half[-1]/(k*k))
sq = arb_poly(half); cu = (sq*sq).truncate(N) if hasattr(arb_poly, 'truncate') else arb_poly((sq*sq).coeffs()[:N])
c2 = cu.coeffs(); h2 = half; block = arb_poly(c2)*sq; W3 = block.coeffs()[:N]
S = arb(0); R = arb(0); a = arb(1); f = arb(1)                    # f = (2n)!/36^n
for n in range(N):
    p = W3[n]*f
    if n in (0, 1, 2, 3): assert p.overlaps(arb([1, 6, 90, 1860][n])/arb(6)**(2*n))
    S += a*p; R += p; a = a*(2*n+1)/(2*n+2); f = f*(2*n+1)*(2*n+2)/36
g = lambda j: (arb(j)/24).gamma()
W = arb(6).sqrt()/(32*arb.pi()**3)*g(1)*g(5)*g(7)*g(11)
lo = S; hi = S + a*(W-R)
j4 = arb(12).sqrt().sqrt(); nulo = j4*lo/arb(6).sqrt(); nuhi = j4*hi/arb(6).sqrt()
nu_low = nulo.lower(); nu_up = nuhi.upper(); fl = lambda x: float(x.mid())
print("Watson's constant", W.str(20), " Y_3 in [%.9f, %.9f]" % (fl(lo/arb(6).sqrt()), fl(hi/arb(6).sqrt())), " nu_3 in [%.9f, %.9f]" % (fl(nu_low), fl(nu_up)), "largest radius", (nuhi.rad()).str(3))
kap = arb(5).sqrt()/(2*j4); s = arb(1127)/10000; one = acb(1); kc = acb(kap)
F = acb.integral(lambda z, d: one/(one-kc*(one-z).log(analytic=d)), acb(0), acb(s), rel_tol=2.0**-80, abs_tol=2.0**-80).real
a3 = (F/2 - nu_up*(1-(1-s).sqrt())).lower(); print("a_3 >= %.10f (value at s = 0.1127)" % fl(a3))
H0 = lambda g2: (1/(1/arb.pi()+arb.pi()/(g2*a3))).lower()
# d = 2: nu_2 = 6^(1/4) Y_2, Y_2 = (1/2) sum a_n^3 = pi/(2 Gamma(3/4)^4)
t = arb(0); b = arb(1)
for n in range(3000): t += b**3; b = b*(2*n+1)/(2*n+2)
nu2 = arb(6).sqrt().sqrt()*arb.pi()/(2*(arb(3)/4).gamma()**4); nu2low = arb(6).sqrt().sqrt()*t/2
print("nu_2 =", nu2.str(12), " partial sum gives nu_2 >= %.6f" % fl(nu2low.lower()))
D = lambda x: arb(x)
st = [("nu_3 <= 0.87894", nu_up < D("0.87894")), ("nu_3 >= 0.87889", nu_low > D("0.87889")), ("bound by hand: 12^(1/4) (W/6)^(1/2) <= 0.9357", j4*(W/6).sqrt() < D("0.9357")),
      ("a_3 >= 0.0034479", a3 > D("0.0034479")), ("nu_2 > 1.08", nu2low > D("1.08")), ("nu_2 in [1.0902, 1.0903]", nu2 > D("1.0902") and nu2 < D("1.0903"))]
st += [("H_0 >= %s at g^2 = %s" % (v, q), H0(arb(q)) > D(v)) for q, v in (("0.01", "0.0000109"), ("0.1", "0.000109"), ("1", "0.001097"), ("10", "0.01093"), ("100", "0.10604"), ("1000", "0.8133"), ("10000", "2.442"))]
if len(sys.argv) > 1: st = [("nu_3 <= 0.87889 (false)", nu_up < D("0.87889")), ("a_3 >= 0.00346 (false)", a3 > D("0.00346")), ("H_0 >= 0.1061 at g^2 = 100 (false)", H0(arb(100)) > D("0.1061"))]
for t_, v in st: print("CERTIFIED" if v else "REFUSED", t_)
print("memory MB %.0f" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
ok = all(v for _, v in st); print("RESULT all statements certified" if ok else "RESULT statements refused: %d of %d" % (sum(not v for _, v in st), len(st))); sys.exit(0 if ok else 1)
