"""Certificate, program B, written separately: python-flint balls; a grid of cells with a bound of the derivatives (mean value form)
in the variables rho and G/rho.  Same four inequalities.  usage: python3 -I -B certificate_b.py [s]"""
import sys
from flint import arb, ctx
ctx.prec = 80
s = arb(sys.argv[1].split("/")[0]) / arb(sys.argv[1].split("/")[1]) if len(sys.argv) > 1 else arb(1) / 80
def ball(a, b): return arb((a + b) / 2, (b - a) / 2 * (1 + 1e-12) + 1e-300)
class D:                                                                  # value and two partial derivatives
    def __init__(o, v, x=0, y=0): o.v, o.x, o.y = arb(v), arb(x), arb(y)
    def lift(b): return b if isinstance(b, D) else D(b)
    def __add__(a, b): b = D.lift(b); return D(a.v + b.v, a.x + b.x, a.y + b.y)
    __radd__ = __add__
    def __neg__(a): return D(-a.v, -a.x, -a.y)
    def __sub__(a, b): return a + (-D.lift(b))
    def __rsub__(a, b): return D.lift(b) - a
    def __mul__(a, b): b = D.lift(b); return D(a.v * b.v, a.x * b.v + a.v * b.x, a.y * b.v + a.v * b.y)
    __rmul__ = __mul__
    def __truediv__(a, b): b = D.lift(b); q = a.v / b.v; return D(q, (a.x - q * b.x) / b.v, (a.y - q * b.y) / b.v)
    def pw(a, e): return D(a.v ** e, e * a.v ** (e - 1) * a.x, e * a.v ** (e - 1) * a.y)
def F(rho, w, line, small):
    """quotient F/(rho(1-rho)) - s for rho > 0; w in [0,1] with G/rho = 1 - rho w"""
    g = 1 - rho * w; G = rho * g; z = 1 - 2 * rho
    if small:                                                             # first line; g - (1-eta) z = rho (2 - w + 7z/3)
        inner = arb(7) / 3 - w - g * (12 * g + 24 * rho * g * g + 6 * z * (2 - w + arb(7) / 3 * z)) / 36 - arb("0.07") * (arb(7) / 2) ** arb(2.5) * rho.pw(arb(0.5))
        return inner * 3 / 7 / (1 - rho) - s
    eta, chi, J, k, cor = {2: (arb(2) / 3, arb(3), arb("0.035"), arb(2) / 3, 1), 3: (arb("0.9"), arb("2.1"), arb("0.092"), arb("1.6"), 0), 4: (arb("0.9"), arb(3), arb("0.092"), arb("1.6"), 0)}[line]
    M = 12 * G + 24 * G * G + 6 * z * G / rho - 6 * (1 - eta if cor else 1) * z * z
    return ((eta - 1) * rho + G - G * M / (4 * chi * chi) - 2 * chi / 3 * J) / k / (rho * (1 - rho)) - s
low = 9.; count = 0; good = True
def check(a, b, c, d, line, small, depth=0):
    global low, count, good
    if not good: return
    count += 1; m = F(D((a + b) / 2), D((c + d) / 2), line, small); box = F(D(ball(a, b), 1, 0), D(ball(c, d), 0, 1), line, small)
    val = m.v + box.x * arb(0, (b - a) / 2 * 1.000001) + box.y * arb(0, (d - c) / 2 * 1.000001)
    if line == 3 and ball(a, b) * (1 - ball(a, b) * ball(c, d)) > 0.3: return      # G > 3/10: other line
    if line == 4 and ball(a, b) * (1 - ball(a, b) * ball(c, d)) < 0.3: return
    if val > 0: low = min(low, float(val.lower())); return
    if depth > 16 or (m.v < 0 and not (line == 3 and (a + b) / 2 * (1 - (a + b) / 2 * (c + d) / 2) > .3) and not (line == 4 and (a + b) / 2 * (1 - (a + b) / 2 * (c + d) / 2) < .3)): good = False; print("not proved near rho, w =", (a + b) / 2, (c + d) / 2, "line", line); return
    e, f = (a + b) / 2, (c + d) / 2
    for q in ((a, e, c, f), (e, b, c, f), (a, e, f, d), (e, b, f, d)): check(*q, line, small, depth + 1)
n = 12
for i in range(n):
    for j in range(n):
        x0, x1 = 1e-6 if i == 0 else (2 / 7 + 1e-12) * (i / n) ** 2, (2 / 7 + 1e-12) * ((i + 1) / n) ** 2; check(x0, x1, j / n, (j + 1) / n, 1, True)
        check(2 / 7 - 1e-12 + (.4 - 2 / 7 + 2e-12) * i / n, 2 / 7 - 1e-12 + (.4 - 2 / 7 + 2e-12) * (i + 1) / n, j / n, (j + 1) / n, 2, False)
        for l in (3, 4): check(.4 - 1e-12 + (.1 + 2e-12) * i / n, .4 - 1e-12 + (.1 + 2e-12) * (i + 1) / n, j / n, (j + 1) / n, l, False)
# rho <= 1e-6: first line at rho = 0 is (3/7)(7/3 - w - (12 + 6(13/3 - w))/36) - s = (3/7)(23/18 - (5/6) w) - s >= 0.19 - s, and it changes by less than 0.01
tiny = arb(3) / 7 * (arb(23) / 18 - arb(5) / 6) - s; good = good and bool(tiny > 0.01)
print(f"cells {count}, smallest lower bound of F/(rho(1-rho)) - s: {low:.2e}")
print("RESULT certificate_b " + ("OK" if good else "REFUSED")); sys.exit(0 if good else 1)
