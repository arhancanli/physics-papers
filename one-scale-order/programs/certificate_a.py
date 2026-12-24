"""Certificate, program A: exact rational arithmetic (fractions), intervals by hand.
Proves the four inequalities of Section 3, Step 5:  F(rho,G) >= s rho(1-rho), s=1/80, on rho in (0,1/2], 1-rho <= G/rho <= 1,
and that the changes caused by small extra hops are at most (3/25) eta_0.  Then prints S_alpha, K_0 and the sizes quoted in the paper.
usage: python3 -I -B certificate_a.py [s]     (s=1/55 must be refused)"""
import sys, math
from fractions import Fraction as Q
s = Q(sys.argv[1]) if len(sys.argv) > 1 else Q(1, 80)
class I:
    def __init__(a, l, h=None): a.l, a.h = Q(l), Q(l if h is None else h)
    def __add__(a, b): b = b if isinstance(b, I) else I(b); return I(a.l + b.l, a.h + b.h)
    __radd__ = __add__
    def __neg__(a): return I(-a.h, -a.l)
    def __sub__(a, b): return a + (-(b if isinstance(b, I) else I(b)))
    def __rsub__(a, b): return I(b) - a
    def __mul__(a, b):
        b = b if isinstance(b, I) else I(b); p = (a.l * b.l, a.l * b.h, a.h * b.l, a.h * b.h); return I(min(p), max(p))
    __rmul__ = __mul__
def cover(f, box, name, cap=60000):
    """f(box) > 0 on the whole box, by bisection"""
    todo, n = [box], 0
    while todo:
        b = todo.pop(); n += 1
        if n > cap: print(f"NOT PROVED {name}"); return False
        v = f(*[I(*x) for x in b])
        if v.l >= 0: continue
        mid = f(*[I((x[0] + x[1]) / 2) for x in b])
        if mid.h < 0: print(f"NOT PROVED {name}: negative at", [float((x[0] + x[1]) / 2) for x in b]); return False
        i = max(range(len(b)), key=lambda i: b[i][1] - b[i][0]); m = (b[i][0] + b[i][1]) / 2
        todo += [b[:i] + [(b[i][0], m)] + b[i + 1:], b[:i] + [(m, b[i][1])] + b[i + 1:]]
    print(f"proved {name}: {n} boxes"); return True
# row 1: eta = 7 rho/3, chi = 3, J <= 0.035 (7 rho/2)^(5/2); rho = x^2, G = rho g, g = 1 - rho u, 0<=u<=1; everything divided by rho
r5 = Q(22918, 1000)                                                       # upper bound of (7/2)^(5/2)
assert r5 ** 2 > Q(7, 2) ** 5 and Q(5346, 10000) ** 2 > Q(2, 7)
def row1(x, u):
    r = x * x; g = 1 - r * u; m = 12 * g + 24 * r * g * g + 6 * (1 - 2 * r) * (Q(13, 3) - u - Q(14, 3) * r)
    return Q(3, 7) * (Q(7, 3) - u - g * m * Q(1, 36) - 2 * Q(35, 1000) * r5 * x) - s * (1 - r)
def row(eta, chi, Jb, k, corner):
    def f(r, g):                                                          # rho and g = G/rho; result is F - s rho(1-rho)
        G = r * g; z = 1 - 2 * r; M = 12 * G + 24 * G * G + 6 * z * g - (6 * (1 - eta) if corner else 6) * z * z
        return (eta * r - r + G - G * M * (1 / (4 * chi * chi)) - 2 * chi * Q(1, 3) * Jb) * (1 / k) - s * r * (1 - r)
    return f
# g runs over [1-rho, 1]: g = 1 - rho u; for rows 3, 4 the condition G <= 3/10 or G >= 3/10 is used by a cut of the rho-g plane
def onu(f): return lambda r, u: f(r, 1 - r * u)
ok = cover(row1, [(Q(0), Q(5346, 10000)), (Q(0), Q(1))], "row 1 (0 < rho <= 2/7)")
ok &= cover(onu(row(Q(2, 3), Q(3), Q(35, 1000), Q(2, 3), True)), [(Q(2, 7), Q(2, 5)), (Q(0), Q(1))], "row 2 (2/7 <= rho <= 2/5)")
f3, f4 = row(Q(9, 10), Q(21, 10), Q(92, 1000), Q(8, 5), False), row(Q(9, 10), Q(3), Q(92, 1000), Q(8, 5), False)
def g3(r, v): lo = 1 - r; G = r * lo + v * (Q(3, 10) - r * lo); return f3r(r, G)     # G between rho(1-rho) and 3/10
def frG(chi):
    def f(r, G):
        z = 1 - 2 * r; q = G * I(1 / r.h, 1 / r.l); M = 12 * G + 24 * G * G + 6 * z * q - 6 * z * z
        return (Q(9, 10) * r - r + G - G * M * (1 / (4 * chi * chi)) - 2 * chi * Q(1, 3) * Q(92, 1000)) * Q(5, 8) - s * r * (1 - r)
    return f
f3r, f4r = frG(Q(21, 10)), frG(Q(3))
ok &= cover(g3, [(Q(2, 5), Q(1, 2)), (Q(0), Q(1))], "row 3 (2/5 <= rho <= 1/2, G <= 3/10)")
def g4(r, v): return f4r(r, Q(3, 10) + v * (r - Q(3, 10)))
ok &= cover(g4, [(Q(2, 5), Q(1, 2)), (Q(0), Q(1))], "row 4 (2/5 <= rho <= 1/2, G >= 3/10)")
# changes: M -> M + 3 eta_0 and G >= rho(1-rho) - eta_0 rho^2/6; largest coefficients of eta_0
a = max(Q(3, 4 * 9) / Q(7, 3), Q(3, 36) * Q(2, 5) / Q(2, 3), Q(3) / (4 * Q(21, 10) ** 2) / 2 / Q(8, 5), Q(3, 36) / 2 / Q(8, 5))
b = max(Q(7, 5) * Q(2, 7) / (6 * Q(7, 3)), Q(7, 5) * Q(2, 5) ** 2 / 6 / Q(2, 3), Q(7, 5) / 4 / 6 / Q(8, 5))
c = a + b <= Q(3, 25) and Q(3, 25) / 50 <= Q(1, 80) - Q(1, 100); ok &= c
print(f"extra hops: coefficients {float(a):.4f} + {float(b):.4f} <= 0.12, and 0.12/50 <= 1/80 - 1/100:", c)
if s == Q(1, 80):
    for eta in (2 / 3, .9):                                               # floating point: J(eta) on a small torus, bounds of [X] 0.035 and 0.092
        L = 60; c1 = [math.cos(2 * math.pi * k / L) for k in range(L)]; s2 = [math.sin(2 * math.pi * k / L) ** 2 for k in range(L)]; J = 0
        for i in range(L):
            for j in range(L):
                for k in range(L):
                    A, w = eta - 1 + (c1[i] + c1[j] + c1[k]) / 3, s2[i] + s2[j] + s2[k]
                    if A > 0 and w > 1e-9: J += A ** 1.5 / math.sqrt(w)
        print(f"J({eta:.4f}) on the torus of side {L}: {J / L ** 3:.4f} (floating point)")
    for al in (4, 5, 6, 7, 8):                                            # floating point: sum over |r|<=60 and the integral beyond
        n = 60; S = sum((1 + math.sqrt(x * x + y * y + z * z)) ** -al * (2 if x else 1) * (2 if y else 1) * (2 if z else 1) for x in range(n + 1) for y in range(n + 1) for z in range(n + 1) if 0 < x * x + y * y + z * z <= n * n)
        S += 4 * math.pi * sum((n + .5 + i) ** 2 / (1 + n + .5 + i) ** al for i in range(200000)); K0 = .25 / (50 * S); sig = 9 - al
        d16 = (1.99 / 104 - 3000 ** -.5) * .25 * (1 - 2 ** (-min(sig, 3) / 16)); ld = 16 * math.log10(d16); ls = max((-ld - math.log10(K0)) / sig, -ld / 3)
        lt = math.log10(K0) + (3 - al) * ls + math.log10(.25 * (1 / 100 - 1 / 104) / 2 / 8 / 3 ** al)
        print(f"size alpha={al}: S={S:.4f}, K_0={K0:.2e} at density 1/2; with every other constant set to 1: log10 del_0={ld:.1f}, log10 s_0={ls:.1f}, log10(t/U)={lt:.0f}")
print("RESULT certificate_a " + ("OK" if ok else "REFUSED")); sys.exit(0 if ok else 1)
