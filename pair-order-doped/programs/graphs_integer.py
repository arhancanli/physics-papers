"""Program B for the numbers of Section 7: fractions only, constants with their radii from plaquette_integer.   python graphs_integer.py [directory of logs] [control]
Inequalities are cleared of denominators: f(rho) < c  <=>  z rho + v min(z rho, l (1-rho)) < c (z - l_1). Square roots are rounded up with isqrt.
control: a bipartite graph (smallest eigenvalue -z) must be refused."""
from fractions import Fraction as Q
from math import isqrt
import sys, pathlib
words = sys.argv[1:]; bipartite = "control" in words; words = [w for w in words if w != "control"]; folder = pathlib.Path(words[0] if words else "logs")
def interval(text, key):
    """key=value+-radius, as a pair of fractions"""
    mid, rad = text.split(" " + key + "=")[1].split()[0].split("+-"); return Q(mid) - Q(rad), Q(mid) + Q(rad)
table = []
for a, b in ((1, 2), (1, 1), (3, 2), (2, 1), (5, 2), (3, 1), (7, 2), (4, 1), (9, 2)):
    text = (folder / f"plaquette_integer_{a}_{b}.log").read_text(); assert "RESULT B OK" in text
    e44, e22, e24, x = (interval(text, k) for k in ("e44", "e22", "e24", "X")); assert x[1] < 0
    low, high = e44[0] + e22[0] - 2 * e24[1], e44[1] + e22[1] - 2 * e24[0]; assert low > 0
    table.append((Q(a, b), low / (-2 * x[0]), high / (-2 * x[1]), -x[1]))
fail = 0
def check(text, good):
    global fail
    fail += not good; print("CHECK", text + ":", bool(good))
def root(p): n = 10 ** 9; return Q(isqrt(4 * p * n * n) + 1, n)                      # upper bound for 2 sqrt(p)
vmax = max(t[2] for t in table)
for u, lo, hi, _ in table: check(f"U={u}: {float(lo):.6f} <= v <= {float(hi):.6f}, on the right side of 1", Q(985, 1000) < lo and hi < Q(10059, 10000) and (lo > 1 if u >= 3 else hi < 1))
def left(z, l, rho, v): return z * rho + v * min(z * rho, l * (1 - rho))
def graph(text, z, l1, l, rho, c):
    if bipartite: l = Q(z)
    monotone = z * rho <= l * (1 - rho) or z > vmax * l                               # f(r) <= f(rho) for all r <= rho
    check(f"{text}: degree {z}, f({rho}) < {float(c)}", monotone and left(z, l, rho, vmax) < c * (z - l1))
half = Q(1, 2); e = Q(1, 100)
graph("eigenvalues in [-12.6,12.6]", 38, Q(126, 10), Q(126, 10), half, Q(998, 1000)); graph("Ramanujan", 38, root(37), root(37), half, Q(973, 1000))
graph("cubic lattice and 18 wires", 24, 6 + root(17) + e, 6 + root(17) + e, Q(1, 5), Q(99, 100)); graph("cubic lattice and 62 wires", 68, 6 + root(61) + e, 6 + root(61) + e, half, Q(97, 100))
check("degree 36 is enough at rho=1/2 with the bound 2 sqrt(z-1)", left(36, root(35), half, vmax) < 36 - root(35))
vlow = max(t[1] for t in table); below = lambda p: root(p) - Q(2, 10 ** 9)
check("no degree from 3 to 35 is", all(left(z, below(z - 1), half, vlow) >= z - below(z - 1) for z in range(3, 36)))
log256 = 8 * (sum(Q(1, k * 2 ** k) for k in range(1, 40)) + Q(1, 2 ** 39))            # upper bound for log 256
u2 = table[3]; assert u2[0] == 2
for rho, zeta, temp in ((half, Q(24, 10), Q(9, 10)), (Q(1, 4), Q(11), Q(41, 10))):
    room = u2[3] * rho * (38 - root(37) - left(38, root(37), rho, u2[2]))
    check(f"U=2, degree 38, Ramanujan, rho={rho}: zeta={float(zeta)} and T={float(temp)} lambda^2 are allowed", 2 * zeta < room and temp * log256 < room)
print("REFUSED" if fail else "RESULT B OK"); sys.exit(1 if fail else 0)
