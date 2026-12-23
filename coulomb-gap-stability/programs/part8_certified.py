"""Part 8. Rigorous enclosures (ball arithmetic, python-flint) of the constants kappa_min, M and L of Section 2. No common code with part 1.
Ewald sum of f(k) = sum over x != 0 of |x|^(-a) cos(k.x), split at s = pi, for k in [0,pi]^d; G(.,.) is the upper incomplete Gamma function:
 f = [ sum_{x!=0} cos(kx) G(a/2, pi x^2)/|x|^a + pi^(d/2) sum_n (|k+2 pi n|^2/4)^((a-d)/2) G((d-a)/2, |k+2 pi n|^2/(4 pi)) - 2 pi^(a/2)/a ] / Gamma(a/2)
TAILS. In all cases used here the left arguments of G(.,.) are at most 1, so G(b,z) <= z^(b-1) e^-z.
 real space, |x|_inf = n > R: term <= pi^(a/2-1) |x|^-2 e^(-pi x^2) <= e^(-pi n^2), at most (2n+1)^d points;
 dual space, |n|_inf = m > R >= 2: |k+2 pi n| >= (2m-1) pi, term <= pi^(a/2+1) (|k+2 pi n|^2/4)^-1 e^-z <= e^-z with z >= pi (2m-1)^2/4.
 Consecutive shells decrease by more than a factor 2, so the tails are at most 2 (2R+3)^d (e^(-pi (R+1)^2) + e^(-pi (2R+1)^2/4)).
CELLS. f decreases in every |k_i| (Lemma 2.1), sigma(k) = sum |e^(i k_i)-1|^2 increases on [0,pi]; so sigma (kappa+f) <= sigma(b)(kappa+f(a)) on
 a cell [a,b]. Cells are bisected until this is below the target.
d = 3, exponent 1. f = 4 pi/|k|^2 + r(k) and sigma <= |k|^2. The limit k -> 0 gives M >= 4 pi. Where kappa + r <= 0 the function is at most 4 pi;
 r = rest + (4 pi/|k|^2)(e^(-|k|^2/(4 pi)) - 1), and the last term is at most -1 + |k|^2/(8 pi). All other cells as before with the target 4 pi.
Option --control: targets below the true values (4.1, 4.8, and 12.4 in three dimensions); they must be refused."""
import sys, itertools
from flint import arb, ctx
ctx.prec = 80
PI = arb.pi(); control = "--control" in sys.argv; ok = True
class F:
    def __init__(s, d, a2, R):                         # exponent a = a2/2
        s.d, s.a, s.R = d, arb(a2) / 2, R; a = s.a; s.G = (a / 2).gamma(); s.real = []
        for x in itertools.product(range(R + 1), repeat=d):
            r2 = sum(c * c for c in x)
            if r2: s.real.append((x, 2 ** sum(c > 0 for c in x) * (PI * r2).gamma_upper(a / 2) / arb(r2) ** (a / 2)))
        s.tail = (2 * arb(2 * R + 3) ** d * ((-PI * (R + 1) ** 2).exp() + (-PI * (2 * R + 1) ** 2 / 4).exp())).upper()
        s.pref = PI ** (arb(d) / 2); s.const = 2 * PI ** (a / 2) / a
    def dual(s, G2): return s.pref * (G2 / 4) ** ((s.a - s.d) / 2) * (G2 / (4 * PI)).gamma_upper((s.d - s.a) / 2)
    def rest(s, k):                                    # everything except the dual term n = 0; the entries of k may be balls
        cs = [[(c * j).cos() for j in range(s.R + 1)] for c in k]; t = arb(0)
        for x, g in s.real:
            for i, j in enumerate(x):
                if j: g = g * cs[i][j]
            t += g
        sq = [{n: (c + 2 * PI * n) ** 2 for n in range(-s.R, s.R + 1)} for c in k]
        for n in itertools.product(range(-s.R, s.R + 1), repeat=s.d):
            if any(n): t += s.dual(sum((sq[i][j] for i, j in enumerate(n)), arb(0)))
        return (t - s.const + arb(0, s.tail)) / s.G
    def f(s, k): return s.rest(k) + s.dual(sum((c * c for c in k), arb(0))) / s.G
def sigma(k): return sum((2 - 2 * c.cos() for c in k), arb(0))
def ball(lo, hi): return arb((lo + hi) / 2, (hi - lo) / 2 * (1 + 2.0 ** -40))
def say(text, cond):
    global ok; ok &= bool(cond); print(("certified      " if cond else "NOT CERTIFIED  ") + text, flush=True)
def show(x, n=8): return f"{float(x.mid()):.{n}g}"
def sup2(fun, kappa, target, N=4096):                  # M <= target on [0,pi]^2; corners in units pi/N; symmetry k1 <= k2
    h = PI / N; r = fun.rest((ball(arb(0), h.upper()),) * 2).upper()    # innermost cell: |k|^2 (kappa + rest) + c |k|^a, |k|^2 <= 2 h^2
    inner = 2 * h * h * (kappa + abs(r)) + fun.pref * arb(4) ** ((2 - fun.a) / 2) * ((2 - fun.a) / 2).gamma() / fun.G * (arb(2).sqrt() * h) ** fun.a
    if not inner < target: return False, 0, inner
    cache = {}; cells = 1; best = arb(0); stack = [(0, 0, N)]; g = lambda i: PI * i / N
    while stack:
        i, j, h = stack.pop()
        if j + h <= i or (i == 0 and j == 0 and h == 1): continue
        if i or j:
            if (i, j) not in cache: cache[(i, j)] = fun.f((g(i), g(j)))
            b = sigma((g(min(i + h, N)), g(min(j + h, N)))) * (kappa + cache[(i, j)])
            if b < target: cells += 1; best = max(best, b.upper()); continue
            if h == 1: return False, cells, b
        h //= 2; stack += [(i, j, h), (i + h, j, h), (i, j + h, h), (i + h, j + h, h)]
    return True, cells, inner
def low2(fun, kappa): return max((sigma((PI * i / 64, PI * j / 64)) * (kappa + fun.f((PI * i / 64, PI * j / 64))) for i in range(1, 65) for j in range(i, 65)), key=lambda v: float(v.mid())).lower()
def sup3(fun, kappa, target, N=64):                    # d = 3, exponent 1: M <= target, target = 4 pi or smaller
    stack = [(0, 0, 0, N)]; g = lambda i: PI * i / N; n2 = n3 = 0; exact = bool(target.overlaps(4 * PI))
    while stack:
        i, j, l, h = stack.pop()
        if j + h <= i or l + h <= j: continue
        a, b = [g(i), g(j), g(l)], [g(i + h), g(j + h), g(l + h)]
        if max(i, j, l) > 0 and sigma(b) * (kappa + fun.f(a)) < target: n3 += 1; continue
        if exact and kappa + fun.rest([ball(x, y) for x, y in zip(a, b)]) - 1 + sum((y * y for y in b), arb(0)) / (8 * PI) < 0: n2 += 1; continue
        if h <= 1: return False, (n2, n3)
        h //= 2; stack += [(i + p * h, j + q * h, l + r * h, h) for p in (0, 1) for q in (0, 1) for r in (0, 1)]
    return True, (n2, n3)
def beta(s): return arb(4) ** (-s) * (s.zeta(arb(1) / 4) - s.zeta(arb(3) / 4))
A, B, C = F(2, 2, 2), F(2, 3, 2), F(3, 2, 2)              # R = 2 for the cells, R = 3 for the constants kappa_min
kA, kB, kC = -F(2, 2, 3).f((PI, PI)), -F(2, 3, 3).f((PI, PI)), -F(3, 2, 3).f((PI,) * 3)
if control:
    for kap, tg in (("1.616", "4.1"), ("2", "4.8")): say(f"1/r, d=2, w(0)={kap}: M <= {tg}", sup2(A, arb(kap), arb(tg))[0])
    say("1/r, d=3, w(0)=kappa_min: M <= 12.4", sup3(C, kC, arb("12.4"))[0])
else:
    for name, km, a2, digits in (("1/r, d=2", kA, 2, "1.615543"), ("r^(-3/2), d=2", kB, 3, "1.906746")):
        s = arb(a2) / 4; closed = 4 * (1 - arb(2) ** (1 - s)) * s.zeta() * beta(s)
        say(f"{name}: kappa_min = {show(km)} (Ewald) = {show(closed)} (closed form with zeta and beta functions)", km.overlaps(closed) and abs(km - arb(digits)) < arb("1e-6"))
    say(f"1/r, d=3: kappa_min = {show(kC, 8)}", abs(kC - arb("1.7475646")) < arb("1e-6"))
    say(f"thresholds 2/kappa_min = {show(2/kA, 5)}, {show(2/kC, 5)}, {show(2/kB, 5)}", all(abs(2 / k - arb(v)) < arb("6e-5") for k, v in ((kA, "1.2380"), (kC, "1.1445"), (kB, "1.0489"))))
    say("kappa_min < 1.616 (d=2), kappa_min < 1.748 (d=3) and 1 - 0.808*1.2376 > 0", kA < arb("1.616") and kC < arb("1.748") and 1 - arb("0.808") * arb("1.2376") > 0)
    for name, fun, kap, label, tg in (("1/r", A, arb("1.616"), "1.616", "4.2"), ("1/r", A, arb(2), "2", "5.05"), ("r^(-3/2)", B, kB, "kappa_min", "5.9")):
        r, n, inner = sup2(fun, kap, arb(tg)); lo = low2(fun, kap)
        say(f"{name}, d=2, w(0)={label}: {show(lo, 5)} <= M <= {tg} ({n} cells; the innermost one contributes at most {show(inner, 2)})", r and lo < arb(tg))
    print(f"               1/r, d=2, w(0)=kappa_min: M >= {show(low2(A, kA), 5)}")
    for label, kap in (("kappa_min", kC), ("1.748", arb("1.748")), ("2", arb(2))):
        r, n = sup3(C, kap, 4 * PI); say(f"1/r, d=3, w(0)={label}: M = 4 pi = {show(4*PI, 6)} ({n[0]} + {n[1]} cells)", r)
    say(f"r^(-3/2), d=2, w(0)=kappa_min: L = 2 w(0) + 4 zeta(3/2) = {show(2 * kB + 4 * (arb(3) / 2).zeta(), 7)}", abs(2 * kB + 4 * (arb(3) / 2).zeta() - arb("14.263")) < arb("1e-4"))
print("RESULT part8", "PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
