"""Part 1. Constants of the potential w(x) = |x|^(-a) for x != 0, w(0) = kappa, on Z^d.
f(k) = sum over x != 0 of |x|^(-a) cos(k.x) is computed in two ways:
  A  heat-kernel integral with theta functions,   B  Ewald sums (error functions / incomplete Gamma functions).
Printed: kappa_min = - min f, the number M(kappa) = sup_k sum_i |e^(i k_i)-1|^2 (kappa + f(k)), and (d = 2, a = 1) an upper
bound for M from a grid that uses that f decreases in every |k_i|. For d = 3, a = 1 the supremum is not attained: it is the limit
4 pi for k -> 0, and a grid without small k gives a number that is too small. Double precision; part 8 certifies the constants.
Option --control: uses w(0) = 1.5 < kappa_min; the check of positive type must then fail."""
import sys, math, itertools
import numpy as np
from scipy.special import gammaincc, gamma, zeta
from scipy.integrate import quad

def theta(k, s):                                   # sum over n in Z of exp(-s n^2) cos(k n)
    if s > 1.0:
        n = np.arange(1, 8); return 1 + 2 * float(np.sum(np.exp(-s * n * n) * np.cos(k * n)))
    n = np.arange(-6, 7); return math.sqrt(math.pi / s) * float(np.sum(np.exp(-(k + 2 * math.pi * n) ** 2 / (4 * s))))

def f_A(k, a):                                     # k != 0
    g = lambda s: s ** (a / 2 - 1) * (math.prod(theta(x, s) for x in k) - 1.0)
    tot = 0.0
    for lo, hi in ((0, 1e-3), (1e-3, .03), (.03, .3), (.3, 1), (1, 4), (4, 40)):
        if lo == 0:                                # near s = 0 the theta product tends to 0 (if k is not tiny): -1 is integrated exactly
            h = lambda s: s ** (a / 2 - 1) * math.prod(theta(x, s) for x in k) if s > 0 else 0.0
            tot += quad(h, lo, hi, limit=200, epsabs=1e-13)[0] - hi ** (a / 2) / (a / 2)
        else: tot += quad(g, lo, hi, limit=200, epsabs=1e-12, epsrel=1e-12)[0]
    return tot / gamma(a / 2)

def Gam(s, x):                                     # upper incomplete Gamma function, also for s <= 0 by recursion
    if s > 0: return gammaincc(s, x) * gamma(s)
    if s == 0:
        from scipy.special import exp1
        return exp1(x)
    return (Gam(s + 1, x) - x ** s * math.exp(-x)) / s

def f_B(k, a, eta=math.pi, R=7):                   # Ewald split at s = eta
    d = len(k); tot = 0.0
    for x in itertools.product(range(-R, R + 1), repeat=d):
        r2 = sum(c * c for c in x)
        if r2: tot += math.cos(sum(p * c for p, c in zip(k, x))) * Gam(a / 2, eta * r2) / r2 ** (a / 2)
    for n in itertools.product(range(-R, R + 1), repeat=d):
        G2 = sum((p + 2 * math.pi * c) ** 2 for p, c in zip(k, n))
        z = G2 / (4 * eta)
        if z < 700: tot += math.pi ** (d / 2) * (G2 / 4) ** ((a - d) / 2) * Gam((d - a) / 2, z)
    return (tot - eta ** (a / 2) / (a / 2)) / gamma(a / 2)

control = "--control" in sys.argv
rng = np.random.default_rng(1); ok = True
for d, a in ((2, 1.0), (2, 1.5), (3, 1.0)):
    diffs = []
    for _ in range(8 if d == 2 else 4):
        k = rng.uniform(.1, math.pi, d); diffs.append(abs(f_A(k, a) - f_B(k, a, R=7 if d == 2 else 5)))
    pi = (math.pi,) * d; km = -f_B(pi, a, R=7 if d == 2 else 5); km2 = -f_A(pi, a)
    kappa = 1.5 if control else km + 1e-9
    n = 41 if d == 2 else 11
    grid = np.linspace(0, math.pi, n)[0:]
    fmin, M = 9e9, 0.0
    for k in itertools.combinations_with_replacement(grid, d):
        if max(k) == 0: continue
        v = f_B(k, a, R=4 if d == 2 else 3); fmin = min(fmin, v); M = max(M, sum(2 - 2 * math.cos(x) for x in k) * (kappa + v))
    pos = kappa + fmin >= -1e-7; note = ""
    if d == 3:
        small = [4 * math.sin(t / 2) ** 2 * (kappa + f_B((t, 0.0, 0.0), a, R=3)) for t in (.3, .1, .03, .01)]
        note = "; for k = (t,0,0), t = 0.3, 0.1, 0.03, 0.01: " + ", ".join(f"{v:.4f}" for v in small) + f"; limit 4 pi = {4*math.pi:.4f}"
        if not control: ok &= max(M, *small) < 4 * math.pi and 4 * math.pi - small[-1] < 1e-3; M = 4 * math.pi
    print(f"d={d} exponent={a}: methods differ by {max(diffs):.1e}; kappa_min = {km2:.6f} (A), {km:.6f} (B); grid minimum of f at (pi,..,pi): {abs(fmin+km)<1e-7}; "
          f"positive type with w(0)={kappa:.4f}: {pos}; M {'on the grid ' if d == 2 or control else ''}= {M:.4f}" + note)
    ok &= pos and max(diffs) < 1e-7 and abs(fmin + km) < 1e-7 and abs(km - km2) < 1e-7
# upper bound for M, d = 2, a = 1, w(0) = kappa: on a cell the factor sum |e^(ik)-1|^2 is largest at the outer corner, f at the inner corner
def upper(kappa):
    best = 0.0; e = [0.0] + [math.pi * 2.0 ** (-j) for j in range(12, 4, -1)] + list(np.linspace(math.pi / 16, math.pi, 121)[1:])
    val = {}
    for i in range(len(e) - 1):
        for j in range(i, len(e) - 1):
            if i == 0 and j == 0: continue
            f = f_B((e[i], e[j]), 1.0, R=3); best = max(best, (4 - 2 * math.cos(e[i + 1]) - 2 * math.cos(e[j + 1])) * (kappa + f))
    return best
if not control:
    for kappa in (1.616, 2.0): print(f"d=2 exponent=1 w(0)={kappa}: upper bound for M outside the innermost cell: {upper(kappa):.4f}")
    b = [math.pi * 2.0 ** (-j) for j in range(11, 25)]; r = max(x * f_B((x, 0.0), 1.0, R=3) for x in b)
    print(f"innermost cell: b * f(b,0) for b = pi/2^11 .. pi/2^24 is at most {r:.4f}")
    print(f"on-site threshold 2/kappa_min: d=2: {-2/f_B((math.pi,)*2,1.0):.5f}, d=3: {-2/f_B((math.pi,)*3,1.0,R=5):.5f}")
    for d in (2, 3): print(f"d={d}: mu/J (spin one) = {2*d*32*math.exp(4):.1f}, mu/t (rotors) = {2*d*16*math.exp(4):.1f}")
    # L for exponent 3/2, d = 2, w(0) = kappa_min: on every line the differences telescope, L = 2 w(0) + 4 zeta(3/2); compared with a direct sum
    a = 1.5; w0 = -f_B((math.pi, math.pi), a); exact = 2 * w0 + 4 * float(zeta(a))
    def Lsum(R):                                       # |x_1| <= R, |x_2| <= R
        x = np.arange(-R, R + 1.0)[:, None]; y = np.arange(-R, R + 1.0)[None, :]
        r1, r2 = np.hypot(x, y), np.hypot(x + 1, y)
        with np.errstate(divide="ignore"): A = np.where(r1 == 0, w0, r1 ** -a); B = np.where(r2 == 0, w0, r2 ** -a)
        return float(np.abs(A - B).sum())
    s = [Lsum(R) for R in (200, 400, 800)]; q = 2 ** -.5; ex = s[2] + (s[2] - s[1]) * q / (1 - q); ok &= abs(ex - exact) < .01
    print(f"d=2 exponent=1.5: L = 2 w(0) + 4 zeta(3/2) = {exact:.4f}; partial sums {s[0]:.3f} {s[1]:.3f} {s[2]:.3f}, extrapolated {ex:.3f}")
print("RESULT part1", "PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
