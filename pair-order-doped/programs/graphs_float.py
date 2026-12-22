"""Program A for the numbers of Section 7: double precision with a margin, constants from plaquette_ball.   python graphs_float.py [directory of logs] [control]
v = V_0/(2|X|), V_0 = e44+e22-2 e24;  f(rho) = (z rho + v min(z rho, l (1-rho)))/G, G = lower bound for z - l_1, l = upper bound for -l_min.
control: the graph is replaced by a bipartite one (l = z), which must be refused."""
import sys, re, os, math
arg = [a for a in sys.argv[1:] if a != "control"]; bad = "control" in sys.argv; D = arg[0] if arg else "logs"; EPS = 1e-6
US = ["1_2", "1_1", "3_2", "2_1", "5_2", "3_1", "7_2", "4_1", "9_2"]; v = {}; X = {}
for u in US:
    s = open(os.path.join(D, "plaquette_ball_%s.log" % u)).read(); assert "RESULT A OK" in s
    c = {k: float(re.search(r"\b%s=\[(-?[0-9.]+) \+/-" % k, s).group(1)) for k in ("e44", "e22", "e24", "X")}     # radii are below 1e-7
    X[u] = abs(c["X"]); v[u] = (c["e44"] + c["e22"] - 2 * c["e24"]) / (2 * X[u])
print("v: " + "  ".join("%s:%.5f" % (u.replace("_", "/"), v[u]) for u in US)); top = max(v.values())
ok = min(v.values()) > .985 + EPS and top < 1.0059 - EPS and all((v[u] > 1 + EPS) == (u in ("3_1", "7_2", "4_1", "9_2")) and abs(v[u] - 1) > EPS for u in US)
print("CHECK 0.985 < v < 1.0059, v > 1 exactly for U >= 3:", ok)
def f(rho, z, G, l, w): return (z * rho + w * min(z * rho, l * (1 - rho))) / G
def case(name, z, l1, l, rho, need):
    global ok
    l = z if bad else l; t = f(rho, z, z - l1, l, top); grow = z > top * l or z * rho <= l * (1 - rho); good = t + EPS < need and grow; ok &= good
    print("CHECK %s: z=%d, l_1<=%.4f, -l_min<=%.4f, f(%.2f) = %.4f < %.3f: %s" % (name, z, l1, l, rho, t, need, good))
r = lambda p: 2 * math.sqrt(p)
case("degree 38, interval 12.6", 38, 12.6, 12.6, .5, .998); case("degree 38, Ramanujan", 38, r(37), r(37), .5, .973)
case("cubic lattice + 18 wires", 24, 6 + r(17) + .01, 6 + r(17) + .01, .2, .99); case("cubic lattice + 62 wires", 68, 6 + r(61) + .01, 6 + r(61) + .01, .5, .97)
zs = [z for z in range(3, 60) if f(.5, z, z - r(z - 1), r(z - 1), top) < 1]; print("CHECK smallest degree with f(1/2) < 1 for l_1 = -l_min = 2 sqrt(z-1): %d" % zs[0]); ok &= zs[0] == 36 and len(zs) == 24
for rho, nz, nt in ((.5, 2.4, .9), (.25, 11., 4.1)):                       # room for eta: |X| G rho (1-f);  eta = 2 zeta = T log(256)/lambda^2
    room = X["2_1"] * (38 - r(37)) * rho * (1 - f(rho, 38, 38 - r(37), r(37), v["2_1"])); good = room / 2 > nz + EPS and room / math.log(256) > nt + EPS; ok &= good
    print("CHECK U=2, degree 38, Ramanujan, rho=%.2f: zeta up to %.3f (need %.1f), T/lambda^2 up to %.3f (need %.1f): %s" % (rho, room / 2, nz, room / math.log(256), nt, good))
print("RESULT A OK" if ok else "REFUSED"); sys.exit(0 if ok else 1)
