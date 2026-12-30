# Curves of Figure 2: estimate of the mean number of photons until some |p_i| exceeds X = a + 5b (d = 3, delta = -Gamma/2), no fitted constant.
# t = (2/3) int_0^X exp(Phi) dx int_0^X exp(-Phi)/D dx, Phi = int_0^x q, photons = 6 t/c0. q: root for the exact jump law, or -2F/D (Fokker-Planck).
# Also: exponent c(theta, u*) = (1/2) int_0^{u*} q(u) du for the thresholds u* = 2 theta + 5 and u* = 1. Floating point, not a proof.
import math

def shm1(q): return q*q/6*(1+q*q/20*(1+q*q/42)) if q < .02 else math.sinh(q)/q-1        # sinh(q)/q - 1

def exact(rp, rm, o):
    def h(q): s = shm1(q); return rp*(math.expm1(q)+math.exp(q)*s)+rm*(math.expm1(-q)+math.exp(-q)*s)+o*s
    lo, hi = 0., 30.
    for _ in range(60):
        m = (lo+hi)/2
        if h(m) > 0: hi = m
        else: lo = m
    return (lo+hi)/2

def second(rp, rm, o): return 4/3*(rp+rm)+o/3
def fokker(rp, rm, o): return -2*(rp-rm)/second(rp, rm, o)

def c(theta, us, slope, n=6000):
    A = 2*theta; o = 4/(1+A*A); w = us/n
    return sum(slope(1/((u+A)**2+1), 1/((u-A)**2+1), o) for u in ((i+.5)*w for i in range(n)))*w/2

def ln_photons(x, slope, n=9000):
    b = x/2; a = b+.5; X = a+5*b; w = X/n; c0 = a*a+b*b; o = 4/c0; phi = z = 0.; P = []
    for i in range(n):
        y = (i+.5)*w; rp = 1/((y+a)**2+b*b); rm = 1/((y-a)**2+b*b); q = slope(rp, rm, o)
        mid = phi+q*w/2; phi += q*w; P.append(mid); z += math.exp(-mid)/second(rp, rm, o)*w
    return math.log(2/3*z*sum(math.exp(p-phi) for p in P)*w*6/c0)+phi

sim = {3.333: 6.681, 4: 7.482, 5: 8.620, 6.667: 10.455, 8.333: 12.367, 10: 14.086, 12.5: 16.738, 14.29: 18.584, 16.67: 21.222, 20: 24.610, 25: 29.674, 33.33: 38.230}
print("theta   c(theta,2theta+5) exact, Fokker-Planck   c(theta,1) exact")
for th in (.1, .25, .5, .75, 1, 2, 5): print(th, f"{c(th, 2*th+5, exact):.4f} {c(th, 2*th+5, fokker):.4f}  {c(th, 1., exact):.4f}")
print("1/eps   ln(photons): simulation, exact slope, Fokker-Planck slope")
for x in (3.333, 4, 5, 6.667, 8.333, 10, 12.5, 14.29, 16.67, 20, 25, 30, 33.33, 36): print(x, sim.get(x, "-"), f"{ln_photons(x, exact):.3f} {ln_photons(x, fokker):.3f}")
print(f"sodium, 1/eps = 195.7: {ln_photons(195.7, exact):.1f} {ln_photons(195.7, fokker):.1f}")
print("RESULT done")
