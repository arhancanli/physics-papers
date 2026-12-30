"""Program 1 for Theorem 3 (ball arithmetic): condition (C) at T = C t^2/U for all U >= U0, boxes in xi = t/U in [0, 1/U0], first box with U = infinity.
g = 1: every chemical potential; g = 1/2: half filling and the window of the repulsive model.   --control: C smaller by 10 per cent, must fail."""
import sys
from math import comb
from flint import arb, ctx
ctx.prec = 100
q = lambda a, b=1: arb(a)/arb(b); half = q(1, 2)
def cond(k, C, g, x1, x2):
    E = lambda l, x: (4*l*l/C)/((q(1, 16)+4*l*l*x*x).sqrt()+q(1, 4))     # D - u/2, decreasing in xi
    th = (g*k*x2/(q(1, 16)+4*k*k*x2*x2).sqrt()*E(arb(k), x1).exp()).upper()
    Q = lambda l: g*(E(arb(l), x1).exp()-1)/2
    mix = sum(arb(comb(k, j))*Q(abs(k-2*j)) for j in range(k+1))/2**k
    return th, (th*Q(k)+(1-th)*mix).upper()
def check(k, C, U0, g, n=20000):
    X = 1/U0; w1 = w2 = 0.
    for i in range(n):
        x1 = arb((X*i/n).lower()) if i else arb(0); x2 = arb((X*(i+1)/n).upper()); th, c = cond(k, C, g, x1, x2)
        w1, w2 = max(w1, float(th)), max(w2, float(c))
        if not (th < 1 and c < 1): return False, w1, w2
    return True, w1, w2
cap = {3: q(39, 10), 2: q(234, 100)}; rows = []
for d, C, g in ((3, 160, 1), (3, 104, half), (2, 58, 1), (2, 38, half)): rows.append((d, arb(C), arb(C)/cap[d], arb(g)))
if "--control" in sys.argv:
    bad = [check(2*d-1, C*9/10, C*9/10/cap[d], g, 2000)[0] for d, C, U, g in rows]; print("rows passed with C - 10 per cent:", sum(bad))
    print("CONTROL not provable, as it must be" if not any(bad) else "CONTROL PASSED: ERROR"); sys.exit(1)
for U0, C in ((100, 147), (200, 128), (500, 106), (1000, 94), (10**5, q(133, 2))): rows.append((3, arb(C), arb(U0), arb(1)))
ok = True
for d, C, U0, g in rows:
    r = check(2*d-1, C, U0, g); ok &= r[0]
    print("d %d g %.1f C %.1f U/t >= %.3f : %s, largest theta %.4f, largest (C) %.4f" % (d, float(g), float(C), float(U0), "proved" if r[0] else "NOT", r[1], r[2]), flush=True)
print("RESULT strong_ball:", "ALL ROWS PROVED" if ok else "NOT PROVED"); sys.exit(0 if ok else 1)
