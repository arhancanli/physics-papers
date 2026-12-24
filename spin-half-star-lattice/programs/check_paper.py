# check_paper.py PAPER.tex LOGDIR [control] : numbers of the paper against the logs and against exact arithmetic. With "control" one number of the paper is changed and the comparison has to fail.
import re, sys, os, math
from fractions import Fraction as Q
t = " ".join(open(sys.argv[1]).read().split()); L = sys.argv[2]; control = "control" in sys.argv
if control: assert "$67$ faces" in t; t = t.replace("$67$ faces", "$68$ faces")
rd = lambda f: open(os.path.join(L, f)).read(); bad = 0; n = 0
def need(s, what):
    global bad, n
    n += 1
    if s not in t: bad += 1; print("NOT IN THE PAPER:", what, "|", s)
def true(c, what):
    global bad, n
    n += 1
    if not c: bad += 1; print("NOT TRUE:", what)
up = lambda x, k: math.ceil(x * 10 ** k - 1e-9) / 10 ** k
space = lambda k: "%d" % k if k < 10000 else "%d\\,%03d" % (k // 1000, k % 1000)
# the certificates of the star lattice
one, two = rd("star_step_one.log"), rd("star_step_two.log"); lo, hi = map(int, re.search(r"\[(\d+)/8192, (\d+)/8192\]", one).groups()); eta = max(Q(8192, lo) - 1, 1 - Q(8192, hi)); f = 2 * eta / (1 + eta)
o1, o2 = rd("star_open_one.log"), rd("star_open_two.log"); lo0, hi0 = map(int, re.search(r"\[(\d+)/8192, (\d+)/8192\]", o1).groups()); f0 = 1 - Q(lo0, hi0); N, beta = 43, Q(9, 2)
true(f == Q(21, 1024) and f0 == Q(97, 861) and eta == Q(84, 8108), "f, f_0, eta"); need("$f=\\frac{21}{1024}$", "f"); need("$f_0=\\frac{97}{861}$", "f_0"); need("=\\frac{84}{8108}$", "eta")
a, b = f * (N + beta), f0 * (N + beta); true(a < 1 and b < 1 + beta and a == Q(1995, 2048) and b == Q(9215, 1722), "the two inequalities")
need("f\\,(N+\\beta)=%s\\ldots<1,\\qquad f_0\\,(N+\\beta)=%s\\ldots<5.5" % (str(math.floor(a * 10000) / 10000), str(math.floor(b * 10000) / 10000)), "the two inequalities, decimals"); need("$Nf=%s\\ldots$" % (math.floor(N * f * 10000) / 10000), "N f"); need("$43f\\le%.3f$" % up(float(43 * f), 3), "43 f")
mu = min(math.log(1 / float(a)), math.log(float((1 + beta) / b))) / 12; true(1.9e-3 < mu < 2.5e-3, "mu")
x19 = {k: re.search(r"patch 19 .* flux %s: (\S+) \.\. (\S+) " % re.escape(k), rd("extremes_19.log")).groups() for k in ("-", "3", "3,4")}
for k, name in (("-", "none"), ("3", "$h_1$"), ("3,4", "$h_1$ and $h_2$")):
    c1 = len(re.findall(r"flux %s p \d+ .* OK" % re.escape(k), one)); c2 = len(re.findall(r"flux %s half .* OK" % re.escape(k), two)); need("$19$ triangles, %s&$[%d,%d]$&$%s$, $%s$&$%d/12$&$%d/4$" % ((name, lo, hi) + x19[k] + (c1, c2)), "table 1, flux " + k)
    true(lo / 8192 < float(x19[k][0]) and float(x19[k][1]) < hi / 8192, "extremes inside the interval")
e = rd("extremes_one.log"); ext = lambda l, k, c: [(float(p), float(q)) for p, q in re.findall(r"patch 13 l %d k %d closed %s flux - p \d size \d+: (\S+) \.\. (\S+)" % (l, k, c), e)]; allx = [(float(p), float(q)) for p, q in re.findall(r"patch 13 l 2 k 0 closed - flux \S+ p \d size \d+: (\S+) \.\. (\S+)", e)]
need("$13$ triangles, all eight&$[%d,%d]$&$%.6f$, $%.6f$&$%d/80$&$%d/32$" % (lo0, hi0, min(p for p, _ in allx), max(q for _, q in allx), len(re.findall(" OK", o1)), len(re.findall(" OK", o2))), "table 1, last row")
sh = max(float(z) for z in re.findall(r"shift (\S+) ", one + two)); pv = min(float(z) for z in re.findall(r"pivot (\S+) ", one + two)); need("the largest shift is $%.1f\\cdot10^{-5}$, and the smallest pivot of a factorisation is $%.1f$" % (math.ceil(sh * 1e6) / 10, math.floor(pv * 10) / 10), "shift and pivot")
size = {int(p): int(s) for p, s in re.findall(r"flux - p (\d+) hi \S+ \S+ size (\d+)", one)}; need("the sizes are " + ", ".join("$%s$" % space(size[p]).replace("1081", "1081") for p in (0, 2, 4, 6, 8, 10)), "sizes of the blocks")
true(sum(size[p] * (p + 1) for p in size) == (3 ** 11 - 1) // 2 and sum(size.values()) == 25653 + 0 * 1, "number of labels")
h = sorted({int(s) for s in re.findall(r"size (\d+) unit", two)}); need("of $%s$ and $%s$ dimensions" % (space(h[1]), space(h[0])), "halves"); true(sum(h) == 25653, "halves"); need("There are $25\\,653$ such labels for $Q_{w,n}$ and $3139$", "labels")
x = ext(2, 0, "n"); need("the extremes are $%.6f$ and $%.6f$" % (min(p for p, _ in x), max(q for _, q in x)), "13 triangles, n closed"); true(1 - min(p for p, _ in x) / max(q for _, q in x) > .055, "f > 0.055")
x = ext(1, 0, "n"); p, q = min(p for p, _ in x), max(q for _, q in x); need("between $%.3f$ and $%.3f$ (floating point), so $f\\ge0.46$" % (math.floor(p * 1000) / 1000, up(q, 3)), "kagome lattice"); true(1 - p / q >= .46, "kagome f")
# geometry
g = rd("geometry_one.log"); m = re.search(r"patch 19: 19 vertices, 34 edges, 11 legs \| blocked (\d+), faces of the disc (\d+), boundary path (\d+) vertices .* disc at most (\d+)", g).groups()
need("has $%s$ elements and lies in the interior of $\\Delta_{u,m}$" % m[0], "blocked"); need("has $%s$ faces. It is a disc" % m[1], "faces"); need("$K_{u,m}$, with $%s$ vertices" % m[2], "path"); need("$\\varrho=%s$" % m[3], "radius"); need("at most $N=%s$ vertices" % re.search(r"RESULT patch 19: at most N = (\d+)", g)[1], "N")
c = re.search(r"in (\d+) cases \{37: 30, .*43: (\d+)\}", g).groups(); need("$%s$ cases. The numbers in (iv) lie between $37$ and $43$, and $43$ occurs $%s$ times" % c, "cases")
m = re.search(r"patch 13: 13 vertices, 24 edges, 9 legs \| blocked (\d+), faces of the disc (\d+), boundary path (\d+) vertices .* disc at most (\d+)", g).groups(); need("has $%s$ elements and lies in the interior of $\\Delta_u$; $\\Delta_u$ is a disc of $%s$ faces whose boundary is one simple closed lattice path $K_u$ with $%s$ vertices; every vertex of $\\Delta_u$ has at most the distance $%s$" % m, "geometry for 13 triangles")
# additional spins
for l, k in ((4, 0), (2, 1), (1, 2)):
    m = re.search(r"norm l %d k %d: eta \S+ 31f (\S+) \| nothing closed: eta0 \S+ 31f0 (\S+)" % (l, k), rd("norm_one.log")).groups(); need("$L(%d,%d)$&norm bound&$%.3f$&$%.3f$" % (l, k, up(float(m[0]) + 5e-5, 3), up(float(m[1]) + 5e-5, 3)), "norm bound")
need("$L(1,1)$&factorisation&$%.3f$&$%.3f$" % (up(31 * (1 - 8160 / 8226), 3), up(31 * (1 - 8090 / 8290), 3)), "L(1,1)"); need("all $%d$ factorisations of program one and all $%d$ of program two" % (len(re.findall(" OK", rd("decorated_one.log"))), len(re.findall(" OK", rd("decorated_two.log")))), "L(1,1), numbers")
s = {(int(l), int(k)): float(z) for l, k, z in re.findall(r"patch hex l (\d) k (\d) flux -: \S+ \.\. \S+ quotient (\S+) OK", rd("spectra.log"))}
need("the quotient is $%.1f$ for the kagome lattice, $%.3f$ for the star lattice, $%.3f$ for $L(1,1)$, $%.3f$ for $L(3,0)$, $%.3f$ for $L(2,1)$, $%.3f$ for $L(4,0)$, $%.3f$ for $L(1,2)$ and $%.3f$ for $L(3,1)$. For $L(5,0)$ and $L(2,2)$ it is $%.3f$ and $%.3f$" % tuple(s[z] for z in ((1, 0), (2, 0), (1, 1), (3, 0), (2, 1), (4, 0), (1, 2), (3, 1), (5, 0), (2, 2))), "quotients")
true(all(v < .967 ** -2 for z, v in s.items() if z not in ((1, 0), (2, 0), (1, 1), (3, 0), (2, 1), (4, 0), (1, 2), (3, 1))) and all(v < s[2, 2] for z, v in s.items() if z[0] + 2 * z[1] >= 7 or z in ((6, 0), (4, 1))), "other quotients")
m = re.search(r"hexagon of the lattice \(2,0\): 24 spins, (\d+) labels .* all (\d+) scalar", rd("explicit_spins.log")).groups(); need("all $%s$ scalar products between the $%s$ labels" % (space(int(m[1])), m[0]), "explicit spins")
c13 = (5 - math.sqrt(13)) / 4; need("$\\ct=\\frac14(5-\\sqrt{13})=0.3486\\ldots$", "one triangle"); true(0.3486 < c13 < 0.3487 and abs(c13 - float(re.search(r"patch tri l 2 k 0 flux -: (\S+)", rd("spectra.log"))[1])) < 1e-6, "one triangle")
true(1 - math.sqrt(3) / 4 - 2 / 16 > .44 and 1 - math.sqrt(1.5) / 2 - 2 / 8 > .13, "one triangle, additional spins")
ok = (bad == 0) != control
print("RESULT check_paper%s: %d comparisons, %d differ" % (" (control)" if control else "", n, bad), "OK" if ok else "FAIL"); sys.exit(not ok)
