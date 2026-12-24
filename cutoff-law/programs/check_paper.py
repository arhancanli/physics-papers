# usage: python check_paper.py LOGDIR [control]
# Compares the numbers printed in cutoff-law.tex with the logs, and the logs with each other.  "control" changes one number of the logs; the comparison must then fail.
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__)); D = sys.argv[1]; control = len(sys.argv) > 2 and sys.argv[2] == "control"
tex = open(os.path.join(here, "..", "cutoff-law.tex")).read()
one, two, grid = (open(os.path.join(D, n + ".log")).read() for n in ("program_one", "program_two", "grid"))
if control: two = two.replace("10.007", "10.107")
bad = []; n = 0
def need(ok, what):
    global n; n += 1
    if not ok: bad.append(what)
def intex(text, what=None): need(text in tex, "not in the paper: " + (what or text))
def get(pattern, log): 
    m = re.search(pattern, log); need(m is not None, "not in the log: " + pattern); return m.groups() if m else ("?",) * 9
for log, word in ((one, "PROGRAM ONE DONE"), (two, "PROGRAM TWO DONE"), (grid, "GRID DONE")): need(word in log, "unfinished: " + word)
# constants
lo, hi, boxes = get(r"c\* lies in \[([\d.]+), ([\d.]+)\]; boxes (\d+)", one); intex("[%s,%s]" % (lo, hi)); intex("$%s$ boxes" % boxes); intex("return $z=%s" % get(r"first return at ([\d.]+)", one)[0])
need(get(r"any starting velocity: largest return energy ([\d.]+) U", two)[0] == "3.1731", "all velocities")
c = re.findall(r"CHAIN encounter \d: energy at the nucleus at most ([\d.]+) U; .* at most ([\d.]+) U", two); need(len(c) == 4, "chains"); intex("$%s$, $%s$, $%s$ and $%s$" % tuple(x[0] for x in c)); intex("$%s\\,U$" % c[0][1]); need(max(float(x[0]) for x in c) < 3.1732, "energy at the nucleus above c*")
need(get(r"eight phases: ([\d. ]+)\n", two)[0].split() == ["3.1731"] * 8, "carrier phases")
a, b = get(r"a=0.35 d=4.50: ([\d.]+); a=0.30 d=6.28: ([\d.]+)", two); intex("$c(\\alpha)=%s$" % a); intex("it is $%s$" % b); intex("the constant is $%s$ and $%s$" % (a, b))
for T in (5, 3): intex("between $%s$ and $%s$ for $T=%d$" % (*get(r"T=%d, eight phases: from ([\d.]+) to ([\d.]+)" % T, two), T))
intex("(we found $%s$)" % get(r"all starts after -2000: ([\d.]+); starts after 0: 3.1731", two)[0])
# spectra: table of the paper, and agreement of the two solvers where the values are above rounding errors
def spectra(log): return {m[0]: dict(z.split(":") for z in m[1].split()) for m in re.findall(r"SPECTRUM (\S+ w=[\d.]+) U=[\d.]+ log10 S at Omega/U (.*)", log)}
s1, s2 = spectra(one), spectra(two); need(len(s1) == 4 and len(s2) == 5, "number of spectra")
for key, name in (("COS w=0.040", "cosine, $\\w=0.04$"), ("COS w=0.020", "cosine, $\\w=0.02$"), ("SIN w=0.020", "sine, $\\w=0.02$"), ("PULSE_A w=0.028", "pulse 1"), ("PULSE_B w=0.028", "pulse 2")):
    row = [l for l in tex.split("\n") if l.startswith(name)]; need(len(row) == 1, "row " + name); v = [x.strip(" $\\") for x in row[0].split("\\\\")[0].split("&")[1:]] if row else []
    want = [s2[key].get(q, "") for q in ("2.50", "2.90", "3.17", "3.40", "3.70", "4.00", "4.40", "4.70", "5.00")]; need(v == want, "table row %s: %s / %s" % (name, v, want))
    for q, x in s1.get(key, {}).items(): need(max(float(x), float(s2[key][q])) < -14 or abs(float(x) - float(s2[key][q])) < .15, "solvers differ: %s at %s" % (key, q))
e = re.findall(r"EDGE .* minus one decade: ([\d.]+) U", one); need(len(e) == 3, "edges"); intex("$%s\\,U$, $%s\\,U$, $%s\\,U$ for" % tuple(e)); r = re.findall(r"RATIO .* minus one decade: ([\d.]+) U", one); intex("gives $%s$, $%s$, $%s$" % tuple(r))
for l in re.findall(r"AMPLITUDE .* true/leading at (.*)", one): intex("&".join("$%s\\,\\ii$" % z[:-1] for z in re.findall(r"U: (\S+?i)(?:;|$)", l)))
m = re.findall(r"over the leading term: ([\d.]+)", two); need(len(m) == 3, "main term"); intex("$%s$, $%s$, $%s$" % tuple(m))
x1, x2 = (re.search(r"COMPARE .*5.2: (.*)", l).group(1).split() for l in (one, two)); need(x1 == x2, "the two solvers"); intex(", ".join("$%s$" % z for z in x1).replace("$" + x1[0] + "$", "\\log_{10}S=" + x1[0] + "$", 1))
g = re.search(r"dx=0.05 .*5.2: (.*)", grid).group(1).split(); intex(", ".join("$%s$" % z for z in g)); need(all(abs(float(p) - float(q)) < .3 for p, q in zip(g, x1)), "grid program")
print("comparisons: %d, failed: %d" % (n, len(bad))); [print("  ", z) for z in bad]; sys.exit(1 if bad else 0)
