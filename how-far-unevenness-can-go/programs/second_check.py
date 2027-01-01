#!/usr/bin/env python3
"""Second check by other means: exact fractions on small resistor networks, closed forms, integration of the one-dimensional
equation, and the usual two-parameter fit of weak antilocalisation. No field solver and nothing in common with verify.py."""
import sys, time, resource, platform, random
from fractions import Fraction as Q
import numpy as np
from scipy.special import digamma
from scipy.optimize import least_squares
T0 = time.time(); random.seed(5); rng = np.random.default_rng(5); BAD = []
def check(name, ok, info=""):
    print(("ok    " if ok else "FAIL  ") + name + ("  " + info if info else ""), flush=True)
    if not ok: BAD.append(name)
def must_fail(name, broken, info=""): check("CONTROL refused: " + name, broken, info)
def solve(n, edges, rhs):
    """exact node potentials, node 0 earthed; edges = (i, j, conductance)"""
    A = [[Q(0)] * n + [Q(r[i]) for r in rhs] for i in range(n)]
    for i, j, g in edges: A[i][i] += g; A[j][j] += g; A[i][j] -= g; A[j][i] -= g
    m = n + len(rhs)
    for p in range(1, n):
        k = next(r for r in range(p, n) if A[r][p] != 0); A[p], A[k] = A[k], A[p]; d = A[p][p]
        A[p] = [x / d for x in A[p]]
        for r in range(1, n):
            if r != p and A[r][p] != 0: f = A[r][p]; A[r] = [x - f * y for x, y in zip(A[r], A[p])]
    return [[Q(0)] + [A[i][n + k] for i in range(1, n)] for k in range(len(rhs))]
def readings(n, edges, a, b):
    f = [[0] * n, [0] * n]
    for k, (p, q) in enumerate((a, b)): f[k][p] += 1; f[k][q] -= 1
    u, v = solve(n, edges, f); return u[a[0]] - u[a[1]], v[b[0]] - v[b[1]], u[b[0]] - u[b[1]], sum(g * g * (u[i] - u[j])**2 * (1 / g)**2 for i, j, g in edges), (u, v)
def grid(k): return [(i * k + j, i * k + j + 1) for i in range(k) for j in range(k - 1)] + [(i * k + j, (i + 1) * k + j) for i in range(k - 1) for j in range(k)]

print("== I by resistor networks in exact fractions: every conductance raised by the same d, compared with the even network")
w = Q(0); lo = Q(99); viol = 0; E = grid(4); n = 16; Ru = readings(n, [(i, j, Q(1)) for i, j in E], (0, 15), (0, 15))[0]
for t in range(40):
    c = Q(random.choice([2, 5, 10])); g = [random.choice([Q(1), c, 1 + (c - 1) * Q(random.randint(0, 9), 9)]) for _ in E]; g[0], g[1] = Q(1), c
    for d in (Q(1, 2), Q(3), Q(-1, 2)):
        R1 = readings(n, [(i, j, x) for (i, j), x in zip(E, g)], (0, 15), (0, 15))[0]; R2 = readings(n, [(i, j, x + d) for (i, j), x in zip(E, g)], (0, 15), (0, 15))[0]
        F = Ru * (1 / R2 - 1 / R1) / d; cs = (c + min(d, 0)) / (1 + min(d, 0)); L = (1 + cs)**2 / (4 * cs); viol += F < 1 or F > L; w = max(w, F / L); lo = min(lo, F)
check("120 finite increments, 4 x 4 network, corners as the two contacts: 1 <= F <= (1+c)^2/(4c)", viol == 0, f"largest share {float(w):.3f}, smallest F {float(lo):.4f}")
for m, c in ((2, Q(4)), (3, Q(9))):    # series of resistors reaches the limit when the share of poor pieces is 1/(1+c)
    N = int(c) + 1; rho = [Q(1)] + [1 / c] * int(c); F = sum(r * r for r in rho) * N / sum(rho)**2
    check(f"{1} poor and {c} good pieces in a row: F = (1+c)^2/(4c) exactly", F == (1 + c)**2 / (4 * c), str(F))
rt = lambda n: (n**.5 + (n - 1)**.5)**2
print("note  reading n channels from one needs c >=", ", ".join(f"n={n}: {rt(n):.2f}" for n in (1.2, 1.5, 2, 3)), "; self-dual two-value film:", ", ".join(f"n={n}: {(n+(n*n-1)**.5)**2:.2f}" for n in (1.2, 1.5, 2, 3)))

print("== I, the assumption broken: uneven phase length, usual two-parameter fit alpha [psi(1/2+b/B) - ln(b/B)]")
f = lambda B, b: np.log(B / b) + digamma(.5 + b / B)
def fit(y, B):
    best = None
    for b0 in (.3, 1, 5, 30):
        r = least_squares(lambda p: (p[0] * f(B, np.exp(p[1])) - y) * 1e2, (1., np.log(b0)), xtol=1e-12, ftol=1e-12)
        if best is None or r.cost < best.cost: best = r
    return best.x[0], np.exp(best.x[1]), np.abs(best.fun).max() / 1e2 / np.abs(y).max()
top = (0,); bot = (9,)
for ratio in (1.5, 2, 4, 10, 30, 100):
    row = []
    for Bmax in (1., 3, 10, 30, 100):
        B = np.linspace(Bmax / 60, Bmax, 60)
        for p in (.1, .3, .5, .7, .9):
            a, b, e = fit(p * f(B, 1.) + (1 - p) * f(B, ratio), B); row.append((a, Bmax, p, e))
    hi, lw = max(row), min(row); print(f"note  two places, B_phi 1 and {ratio}: fitted prefactor {lw[0]:.3f} (range to B={lw[1]:g}, share {lw[2]}, misfit {lw[3]:.1e}) to {hi[0]:.3f} (range to B={hi[1]:g}, share {hi[2]}, misfit {hi[3]:.1e}) times the true one")
    top = max(top, hi); bot = min(bot, lw)
B = np.linspace(.1, 10, 60); a, b, e = fit(f(B, 1.7), B); check("fit returns the prefactor of one even film", abs(a - 1) < 1e-6 and abs(b - 1.7) < 1e-5, f"{a:.7f}")
x = np.logspace(-4, 4, 400); s = np.gradient(f(x, 1.), np.log(x)); check("local slope of the formula against ln B lies between 0 and 1", s.min() > -1e-6 and s.max() < 1 + 1e-4, f"{s.min():.1e} to {s.max():.4f}")

print("== II: least eigenvalue of (v'/g)' + k^2 v/g = 0, v = 0 at both edges, piecewise constant g, angle equation in closed form")
def kmin(g, W=1.):
    """least k W by bisection on the number of half turns; transfer of (v, v'/(g k)) through each layer"""
    l = W / len(g)
    def turn(k):
        th = 0.
        for x in g:      # v = r sin th, v'/(k x) = r cos th /x0 ... use tan phi = x * tan th inside each layer
            n = np.floor(th / np.pi + .5); ph = np.arctan(np.tan(th - n * np.pi) / x) + n * np.pi if abs(np.cos(th)) > 1e-14 else th
            ph += k * l; n = np.floor(ph / np.pi + .5); th = np.arctan(np.tan(ph - n * np.pi) * x) + n * np.pi if abs(np.cos(ph)) > 1e-14 else ph
        return th
    a, b = 0., 60.
    for _ in range(60):
        m = (a + b) / 2
        if turn(m) < np.pi: a = m
        else: b = m
    return a
check("even strip: pi", abs(kmin([1.] * 8) - np.pi) < 1e-9, f"{kmin([1.]*8):.9f}")
for c in (2., 4., 15.3, 100.):
    th = 4 * np.arctan(c**-.5); v = [kmin(np.where(rng.random(12) < .5, 1., c)) for _ in range(150)] + [kmin(np.exp(rng.random(12) * np.log(c))) for _ in range(50)]
    ed = kmin([c, 1., 1., c]); ce = kmin([1., c, c, 1.])
    check(f"c={c}: 200 random profiles above 4 arctan(c^-1/2) = {th:.5f}; outer quarters good: equal", min(v) >= th - 1e-9 and abs(ed - th) < 1e-9, f"least random {min(v):.4f}, good edges {ed:.5f}, good middle {ce:.5f}")
must_fail("rate pi/sqrt(c)... raised by 1 per cent: 4.04 arctan", ed < 1.01 * th)
print("note  decay length l needs c >= cot^2(W/4l):", ", ".join(f"l={l:g}W: {1/np.tan(.25/l)**2:.2f}" for l in (.4, .5, 1, 2, 5)), "; with anisotropic patches (pi l/W)^2:", ", ".join(f"{(np.pi*l)**2:.2f}" for l in (.4, .5, 1, 2, 5)))
# the differential inequality behind the prefactor: integrate the extreme case, length reached for a given A
for A in (1.01, 1.2, 2.):
    D = np.concatenate([np.linspace(0, 1, 4001) ** 3 * 40]); h = 1 / (A * np.exp(D) - 1); L = np.trapezoid(h, D); check(f"prefactor integral, A={A}: k L = ln(A/(A-1))", abs(L - np.log(A / (A - 1))) < 1e-3, f"{L:.5f}")

print("== III in exact fractions")
viol = 0; w = 0
for t in range(150):
    n = random.randint(4, 7); ed = [(i, j) for i in range(n) for j in range(i) if random.random() < .75 or j == i - 1]; g = [Q(random.randint(1, 30), random.randint(1, 30)) for _ in ed]
    A, B = Q(1, random.randint(1, 5)), Q(random.randint(1, 8)); fac = [random.choice([A, B]) for _ in ed]; c4 = random.sample(range(n), 4); a, b = (c4[0], c4[1]), (c4[2], c4[3])
    Ra, Rb, R, _, _ = readings(n, [(i, j, x) for (i, j), x in zip(ed, g)], a, b); R2 = readings(n, [(i, j, x / y) for (i, j), x, y in zip(ed, g, fac)], a, b)[2]
    d2 = (R2 - (A + B) / 2 * R)**2; l2 = ((B - A) / 2)**2 * Ra * Rb; viol += d2 > l2; w = max(w, float(d2 / l2)**.5 if l2 else 0)
check("150 random networks: |R4' - (A+B)/2 R4| <= (B-A)/2 sqrt(Ra Rb)", viol == 0, f"largest share {w:.3f}")
A, B = Q(1), Q(7); ring = [(0, 1), (1, 3), (0, 2), (2, 3)]; e1 = [(i, j, Q(1)) for i, j in ring]; e2 = [(i, j, 1 / r) for (i, j), r in zip(ring, (A, B, B, A))]
Ra, Rb, R, _, _ = readings(4, e1, (0, 3), (1, 2)); R2 = readings(4, e2, (0, 3), (1, 2))[2]
check("ring of four resistors, crossed contacts: limit reached exactly", abs(R2 - (A + B) / 2 * R) == (B - A) / 2 and Ra == Rb == 1, f"R4 = {R}, R4' = {R2}")
must_fail("nine tenths of the limit", abs(R2 - (A + B) / 2 * R) > Q(9, 10) * (B - A) / 2)
# sign: rim contacts 0,1,2,3 in this order, current 0 -> 3, voltage 1 - 2. One flat layer never negative; two layers joined only at the contacts can be
def rim(k): return 0, k - 1, k * k - 1, k * (k - 1)
neg = 0; mn = Q(9)
for t in range(60):
    k = 3; E = grid(k); p = rim(k); g = [Q(10)**random.randint(-3, 3) for _ in E]; r = readings(9, [(i, j, x) for (i, j), x in zip(E, g)], (p[0], p[3]), (p[1], p[2]))[2]; neg += r < 0; mn = min(mn, r)
check("60 flat 3 x 3 networks with contrast up to 10^6, neighbouring rim contacts: never negative", neg == 0, f"least {float(mn):.1e}")
def two_layers(c):
    """layer 1: path of good squares joins contacts 0 and 2 through the middle; layer 2 joins 1 and 3; all others poor; joined at the contacts only"""
    E = grid(3); p = rim(3); ed = []; idx = {0: {}, 1: {}}; cnt = 4
    for l in (0, 1):
        for v in range(9): idx[l][v] = p.index(v) if v in p else None
        for v in range(9):
            if idx[l][v] is None: idx[l][v] = cnt; cnt += 1
    path = ({(0, 1), (1, 4), (4, 7), (7, 8)}, {(1, 2), (1, 4), (4, 7), (6, 7)})
    for l in (0, 1):
        for i, j in E: ed.append((idx[l][i], idx[l][j], c if (i, j) in path[l] else Q(1)))
    return readings(cnt, ed, (0, 3), (1, 2))
last = None
for c in range(1, 60):
    Ra, Rb, R, _, _ = two_layers(Q(c))
    if c == 1: gg = float(Ra * Rb)**.5 / float(R); need = (gg + 1) / (gg - 1)
    if R < 0: last = c; break
check("two layers joined only at the contacts read negative, and not below the unevenness (g+1)/(g-1)", last is not None and last > need, f"g = {gg:.3f}, needed {need:.2f}, seen from c = {last}")
# false residual term: squares of T^2 and T^3 conductors, crossed or side contacts
print("== residual term kappa_0/T: two contacts cannot invent one, four contacts can (conductors of T^2 and T^3 only)")
def ring5(T, e=Q(0)):
    k2, k3 = T**2, T**3; return readings(5, [(0, 1, k2 * (1 + e)), (1, 4, k3), (4, 3, k2), (0, 2, k2), (2, 3, k3)], (1, 2), (0, 3))
bad = 0
for T in (Q(2, 5), Q(1, 5), Q(1, 10), Q(1, 20), Q(1, 100)):
    Ra, Rb, R, _, _ = ring5(T); k4 = 1 / abs(R) / T; bad += k4 != 2 + 3 * T; R5 = abs(ring5(T, Q(1, 20))[2])
    print(f"      T={float(T):.2f}: four contacts {float(k4):.4f}, two contacts {float(1/Ra/T):.5f} and {float(1/Rb/T):.5f}; one conductor 5 per cent better: four contacts {float(1/R5/T):.4f}")
check("four contacts read kappa/T = 2 + 3 T exactly", bad == 0)
p = .1; print("note  Lorenz ratio over L0 at least 1/(1+p(g-1)/(2(1+p))), p=.1:", ", ".join(f"g={g}: {1/(1+p*(g-1)/(2*(1+p))):.3f}" for g in (1.43, 1.85, 2.69, 10, 17)))
m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss; print(f"peak {m/(1048576 if platform.system()=='Darwin' else 1024):.0f} MB, {time.time()-T0:.0f} s; {'ALL PASSED' if not BAD else 'FAILED: ' + '; '.join(BAD)}"); sys.exit(bool(BAD))
