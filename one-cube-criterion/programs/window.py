"""How large is the cube?  Rough counts (floating point, estimates, not theorems).  Also the harmonic approximation for t(r)."""
import math
import numpy as np
L2 = math.log2
def worst(theta, s, eps):
    """log10 k, l = 2^k: the conditions of the proof: no bad cube at all, cost of a link at most 2^(eps k/20)."""
    kap2 = s / 4
    def good(logk):
        k = 10.**logk; r = 2 * (5000 * k / kap2) ** (1 / (1 + theta)); return L2(8 / math.sqrt(kap2)) + 12 * r * (L2(384e4) + 2 * L2(10) * logk) <= eps * k / 20
    lo, hi = 1., 250.
    while hi - lo > 1e-6:
        mid = (lo + hi) / 2; lo, hi = (lo, mid) if good(mid) else (mid, hi)
    return hi
print("(a) the proof as it stands, s = 1/2: side l = 2^k with")
EPS = lambda th: min(.05, (.5 - th) / 2)         # the choice in the proof of Theorem 2.1
for th in (.1, .25, .4, .45): print(f"    theta = {th}: k about 10^{worst(th, .5, EPS(th)):.1f}")
for s in (.5, 1.):
    k, th = min((worst(j / 1000, s, EPS(j / 1000)), j / 1000) for j in range(100, 500)); print(f"    best exponent for s = {s}: theta = {th}, k about 10^{k:.1f}")
def harmonic(D, rho, rs, M=160):
    """t(r) = mean over p of |b(p)|^2 ((1+gam(D sin^2-cos^2))/(1-gam))^(1/2), cos = 2 rho - 1 (linear spin waves); p on a shifted grid"""
    p = (np.arange(M) + .5) * 2 * np.pi / M; c = np.cos(p); gam = (c[:, None, None] + c[None, :, None] + c[None, None, :]) / 3; c2 = (2 * rho - 1) ** 2
    S = np.sqrt((1 + gam * (D * (1 - c2) - c2)) / (1 - gam)); out = []
    for r in rs:
        f = (np.sin(r * p / 2) / (r * np.sin(p / 2))) ** 2; out.append(float(np.einsum("i,j,k,ijk", f, f, f, S, optimize=True)) / M**3)
    return out
rs = (1, 2, 4, 8, 16); print("(b) harmonic approximation of t(r) (not a proof), r =", rs)
for name, D, rho in (("V = 0,  density 1/2", 0, .5), ("V = 0,  density 1/4", 0, .25), ("V = 2t, density 1/4", 1, .25)):
    t = harmonic(D, rho, rs); print(f"    {name}: " + " ".join(f"{x:.4f}" for x in t) + "   t r^2: " + " ".join(f"{x*r*r:.2f}" for x, r in zip(t, rs)) + "   t <= r^(-1.1)/8 from r =", next((r for x, r in zip(t, rs) if x <= r**-1.1 / 8), None))
ct = harmonic(1, .25, (16,))[0] * 256
def mean_cost(m2, hop, steps):
    """log2 of the bound for the mean of (psi(tau)/psi(tau+y))^2 with averages in place of worst cases; the largest term over the sides r"""
    best = (0, 0)
    for j in range(2, 24):
        r = 2**j; n = 10.
        tail = lambda n: L2(6 * r**4 * 64 / m2 * 73728) + 4 * L2(n) + 2 * 2 * steps * r * L2(hop * (n + 1) ** 2) - 2 * n
        while tail(n) > -1: n *= 1.05
        q = r / 2; X = .058 * m2 / (q**-3 + min(1, ct / q**2)); best = max(best, (L2(64 / m2) + 2 * steps * r * L2(hop * n * n) - X, r))
    return best
for hop, steps, name in ((384, 6, "exchanges of this paper"), (208, 3, "shorter paths, 3r hops")):
    B, r = mean_cost(.6, hop, steps); print(f"(c) averages in place of worst cases, t(r) = {ct:.2f}/r^2, m^2 = .6, {name}: mean cost 2^{B:.0f}, from cubes of side {r}; l of about this size, k about 10^{math.log10(B):.1f}")
for a in (10, 12, 24, 36): print(f"(d) bits with which a cube of side {a} refuses a particle: {.058*.6/(a**-3+ct/a**2):.1f}")
