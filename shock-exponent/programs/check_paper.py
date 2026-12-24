"""usage: check_paper.py LOGFOLDER [control]
Compares the two programs with each other, the walk with them, and the numbers printed in the paper with the logs.
With "control" one number in the logs is changed by a small amount; the comparison must then fail."""
import os, re, sys
folder = sys.argv[1]; control = len(sys.argv) > 2; here = os.path.dirname(os.path.abspath(__file__)); bad = []; count = 0

def read(name): return open(os.path.join(folder, name + ".log"), encoding="utf-8").read()
def table(text):
    d = {}
    for line in text.splitlines():
        w = line.split()
        if len(w) >= 4 and re.fullmatch(r"\d", w[1]) and re.fullmatch(r"[\d.]+", w[2]) and w[0] != "walk": d[w[0], w[1], w[2]] = [float(x) for x in w[3:]] if re.fullmatch(r"[-\d.e+ ]+", " ".join(w[3:])) else line
    return d
def need(ok, what):
    global count; count += 1
    if not ok: bad.append(what)

exact, one, two = read("exact"), table(read("program_one")), table(read("program_two"))
if control: one["iso", "4", "0.3"][0] += 2e-6
for name in ("exact", "program_one", "program_two"): need("RESULT %s done" % name in read(name), name + " not complete")
need("False" not in exact and exact.count("True") >= 6 and "largest_E1/(theta_eps^4) 20.2142" in exact and "2.8006" in exact, "exact.py")

# the two programs against each other
for k, v in two.items():
    if k[0] == "iso" or k[0].startswith("law"): need(abs(v[0] - one[k][0]) < 5e-8, k)
    elif k[0] == "fast": need(abs(v[0] - one[k][0]) < 2e-7, k)
    elif "diffusion" in k[0]: need(abs(v[0] - one[k][0]) < 1e-6 or k[0] == "fastdiffusion" and abs(v[0] - one[k][0]) < 2e-5, k)
    elif k[0].startswith("time"): need(abs(v[0] / one[k][0] - 1) < 1e-4, k)
need(sum(k[0] == "iso" for k in two) == 12 and "200 of 200" in two["thirdorder", "0", "0"], "program_two")
q = [float(x) for x in one["bounds", "0", "0"].split(":")[1].split()]; need(len(q) == 4 and max(q) <= 1, "bounds of the proof")
q = [float(x) for x in re.findall(r": ([\d.]+) \(bound", two["circle", "0", "0"])]; need(len(q) == 2 and q[0] <= 2.7 and q[1] <= 2.8007, "circle")

# Theorem 2.3 with u1 <= 0.01, and the size of the true constant
for (kind, r, u), v in two.items():
    if kind == "iso":
        R, U = float(r), float(u); c = abs(v[0] - 3 * R / (R - 1) + .6 * (R + 1) / (R * (R - 1)) * U * U) * (R - 1) / U ** 3
        need(0.43 < c < 0.71, "true constant %s %s %.3f" % (r, u, c))

# the walk
walk = [l.split() for l in read("walk").splitlines() if l.startswith("walk ")] if os.path.exists(os.path.join(folder, "walk.log")) else []
for w in walk:
    s, e = 3 + float(w[3]) / float(w[4]), float(w[3]) ** .5 / float(w[4]); r = float(w[1]); need(abs(s - two["iso", w[1], w[2]][0]) < 4 * e, "walk r=%s" % w[1]); need(abs(s - 3 * r / (r - 1)) > 6 * e, "walk against the textbook value")

# the text
path = os.path.join(here, "..", "shock-exponent.tex")
if os.path.exists(path):
    tex = open(path, encoding="utf-8").read(); rows = re.findall(r"^(\d) & ([\d.]+) & (.*?) \\\\$", tex, re.M); need(len(rows) == 19, "19 rows in the tables, found %d" % len(rows))
    for i, (r, u, rest) in enumerate(rows):
        x = [float(y.strip("$ ")) for y in rest.split("&")]; kind = "iso" if i < 12 else "fastdiffusion" if u == "0.5" else "diffusion"; R, U = float(r), float(u); s0 = 3 * R / (R - 1); tol = 1.1e-5 if kind == "fastdiffusion" else 6e-7
        need(abs(x[0] - one[kind, r, u][0]) < tol and abs(x[1] - two[kind, r, u][0]) < tol, ("table", r, u)); need(abs(x[2] - (two[kind, r, u][0] - s0) / U ** 2) < 6e-5 + 1e-5 * (kind == "fastdiffusion") * 4, ("column 5", r, u))
        need(abs(x[3] + .6 * (R + 1) / (R * (R - 1))) < 6e-5 and abs(x[4] - one["eq30", r, u][1]) < 6e-5 and abs(x[5] + (2 * R - 1) / R ** 2 / (R - 1)) < 6e-5, ("columns 6-8", r, u))
    def printed(text, value, digits): need(text in tex and abs(float(text) - value) <= .51 * 10 ** -digits, ("text", text, value))
    for name, t in (("law:hg.5/hg.5", "-0.2503"), ("law:iso/hg.5", "-0.2529"), ("law:mix/hg-.3", "-0.2612")): printed(t, two[name, "4", "0.03"][1], 4)
    for u, t in (("0.03", "-0.0135"), ("0.01", "-0.0097"), ("0.003", "-0.0084")): printed(t, one["notinvariant", "4", u][0], 4)
    for u, t in (("0.3", "-0.541"), ("0.1", "-0.506"), ("0.03", "-0.493")): printed(t, two["time:1,1", "4", u][1], 3)
    printed("3.829", two["fast", "3", "0.9"][0], 3); printed("4.176", 4.5 - .6 * .9 * .3 * 1.2 / .6, 3); printed("20.2142", float(re.search(r"theta_eps\^4\) ([\d.]+)", exact).group(1)), 4)
    need(all(t in tex for t in ("3.9733\\pm0.0007", "4.4558\\pm0.0026", "0.952\\,t_0", "2.8007")), "numbers of the walk in the text")
print("comparisons:", count, "failed:", len(bad), bad[:6]); print("PAPER AGREES" if not bad else "FAILED"); sys.exit(1 if bad else 0)
