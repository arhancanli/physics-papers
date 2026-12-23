"""Compares the table and the quoted numbers of the paper with the logs. usage: check_paper.py LOGFOLDER"""
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__)); log = lambda n: open(os.path.join(sys.argv[1], n + ".log")).read(); tex = open(os.path.join(here, "..", "magic-angle.tex")).read(); ok = True
NAMES = ["105-70", "105-80", "108-70", "108-80", "110-70", "110-80", "105-82"]


def want(name, cond):
    global ok; print(("ok     " if cond else "WRONG  ") + name); ok &= bool(cond)


t = tex[tex.index("\\midrule") + 8:tex.index("\\bottomrule")]; rows = [[c.strip(" $\n") for c in r.split("&")] for r in t.split("\\\\") if "&" in r]; raw = log("figure_data"); num = lambda s: float(s.replace(",", ""))
want("seven lines in the table", len(rows) == 7)
for n, r in zip(NAMES, rows):
    a, b, c = log("A-row-" + n), log("B-row-" + n), log("C-row-" + n); count = n != "108-80"; tail = "with exactly two Dirac points" if count else "without count"; ratio = 79.7 / 97.5 if "/" in r[1] else float(r[1])
    for P, l in (("A", a), ("B", b)):
        h = re.search(r"^row \S+: w_AB (\S+) meV, ratio (\S+), hbar v (\S+) meV A, theta (\S+); alpha .*; A (\S+) B (\S+) meV", l, re.M); v = [float(x) for x in h.groups()]
        want("line %s, program %s: parameters and bounds" % (n, P), abs(v[0] - float(r[2])) < 1e-9 and abs(v[1] - ratio) < 1e-6 and abs(v[2] / 1000 - float(r[3])) < 1e-9 and v[3] == float(r[0]) and v[4] == float(r[4]) and v[5] == float(r[5]))
        want("line %s, program %s: %s" % (n, P, tail), re.search(r"^RESULT %s row %s %s OK$" % (P, n, tail), l, re.M) and "NOT PROVED" not in l.replace("cone NOT PROVED", "") and (not count or "cone PROVED" in l))
    m = [int(re.search(p, l).group(1)) for p, l in ((r"window.*: PROVED, (\d+) squares", a), (r"window.*: PROVED, (\d+) squares", b), (r"(\d+) triangles", c))]
    want("line %s: numbers of pieces %s" % (n, m), m == [int(num(x)) for x in r[8:11]]); want("line %s, program C: window, no violation" % n, "RESULT C row %s window only OK" % n in c and " 0 violations" in c)
    h = re.search(r"row %s: largest \|E\| of the pair (\S+) meV, smallest \|E\| of the others (\S+) meV" % n, raw); want("line %s: floating-point values %s inside the bounds" % (n, h.groups()), list(h.groups()) == r[6:8] and float(r[6]) <= float(r[4]) and float(r[7]) >= float(r[5]))
for P in "AB":
    for s, k in (("E1", 6), ("E2", 3), ("E3", 3)):
        L = [log("%s-range-%s-%d" % (P, s, i)) for i in range(k)]; want("range %s, program %s: %d pieces" % (s, P, k), all(re.search(r"^RESULT %s range %s piece %d of %d: .* OK$" % (P, s, i, k), x, re.M) for i, x in enumerate(L)))
    want("program %s: comparison at Gamma" % P, re.search(r"^RESULT %s gamma: .* 3.697, 24.75 and 3.248, 39.11 .* OK$" % P, log(P + "-gamma"), re.M))
src = open(os.path.join(here, "cert_a.py")).read(); sets = re.search(r"^RANGES = (.*)$", src, re.M).group(1); want("parameter sets of Theorem 1.3", all(x in sets for x in ("0.55, 0.61, 0.6, 0.82, 0.0, 0.011, 0.068", "0.55, 0.61, 0.0, 0.6, 0.0, 0.011, 0.12", "0.50, 0.55, 0.0, 0.82, 0.0, 0.011, 0.136")))
for P in "ABC": x = log(P + "-controls"); want("program %s: five false statements refuted" % P, x.count("certified") == 5 and x.count("refused") == 5 and "ACCEPTED" not in x and re.search(r"^RESULT .* OK$", x, re.M))
c = log("A-controls"); q = [re.search(p + r".*certified energy in \[(\S+), (\S+)\] meV", c).groups() for p in ("A below the true width", "B above the true gap")]; y = re.search(r"energy of the pair of \$(-?[\d.]+)\\meV\$ and another energy of \$(-?[\d.]+)\\meV\$", tex).groups()
want("energies of the controls %s" % (y,), all(abs(float(u) - float(x)) < 6e-4 for u, z in zip(y, q) for x in z))
t = tex[tex.index("interval for the next energy"):]; t = t[t.index("\\midrule") + 8:t.index("\\bottomrule")]; T = [re.findall(r"[\d.]+", r) for r in t.split("\\\\") if "&" in r]; want("table of cut-offs, %d lines" % len(T), len(T) == 5 and T == [list(x) for x in re.findall(r"cut-off (\S+): (\d+) sites, E_\+ in \[(\S+), (\S+)\], next in \[(\S+), (\S+)\]", raw)])
t = tex[tex.index("false statement &"):]; t = t[t.index("\\midrule") + 8:t.index("\\bottomrule")]; T = [[c.strip(" $\n") for c in r.split("&")] for r in t.split("\\\\") if "&" in r]; E = lambda P: [float(x) for x in re.findall(r"certified energy in \[(\S+),", log(P + "-controls"))]
want("table of controls", len(T) == 5 and all(abs(float(r[4]) - x) < 6e-3 and abs(float(r[5]) - y) < 6e-3 for r, x, y in zip(T, E("A"), E("C"))))
v = [float(x) for n in NAMES if n != "108-80" for x in re.findall(r"v0 >= (\S+),", log("A-row-" + n))]; y = re.search(r"lie between \$([\d.]+)\$ and \$([\d.]+)\$", tex).groups(); want("velocities %s" % (y,), 0 <= min(v) - float(y[0]) < 1e-4 and 0 <= float(y[1]) - max(v) < 1e-4)
print("RESULT check_paper " + ("OK" if ok else "FAILED")); sys.exit(0 if ok else 1)
