#!/usr/bin/env python3
"""Compares the logs of the two programs with each other and with the table and the numbers printed in the paper. usage: check_paper.py LOGFOLDER"""
import pathlib, re, sys
here = pathlib.Path(__file__).resolve().parent; logs = pathlib.Path(sys.argv[1]); tex = (here.parent / "kagome-dimers.tex").read_text()
problems = []
def need(ok, text):
    if not ok: problems.append(text); print("DIFFERENT", text)
def read(n): return (logs / (n + ".log")).read_text()
out = {n: read(n) for n in ("spins", "dimers")}
for n, s in out.items():
    need(s.strip().splitlines()[-1] == "RESULT %s ok" % n, "%s.log: last line" % n); need("FAIL" not in s and "Error" not in s, "%s.log: a failed test" % n)
    c = read(n + "_control"); need("CONTROLS REFUSED 3 of 3" in c and c.count("FAIL control") == 3, "%s_control.log: every altered statement must be refused" % n)
row = {n: {l.split()[1]: l.split()[2:] for l in s.splitlines() if l.startswith("ROW")} for n, s in out.items()}
gap = {n: {tuple(l.split()[1:3]): float(l.split()[3]) for l in s.splitlines() if l.startswith("GAP")} for n, s in out.items()}
need(len(row["spins"]) == 13 and row["spins"].keys() == row["dimers"].keys(), "13 rows in both logs"); need(len(gap["spins"]) == 26 and gap["spins"].keys() == gap["dimers"].keys(), "26 numerical gaps in both logs")
need(all(abs(gap["spins"][k] - gap["dimers"][k]) < 2e-4 for k in gap["spins"]), "numerical gaps of the two programs")
name = lambda c: "t=4321,v3=0.15" if "(4,3,2,1)" in c and "0.15" in c else "t=4321" if "(4,3,2,1)" in c else "x=" + re.search(r"x=([\d.]+)", c).group(1) if "x=" in c else "v3="
body = tex[tex.index(r"$4\times4$\\\midrule"):tex.index(r"\bottomrule")]; seen = 0
for line in body.splitlines()[1:]:
    c = [x.strip(" $\\") for x in line.rstrip("\\ ").split("&")]
    if len(c) != 7: continue
    keys = ["v3=" + s + re.search(r"([\d.]+)\$?$", c[0].strip("$ ")).group(1) for s in "+-"] if r"\pm" in c[0] else [name(c[0])]
    for k in keys:
        seen += 1; small = min(gap["spins"]["4x4", q] for q in keys)
        for n in row:
            a = row[n][k]; need(all(abs(float(x) - float(y)) <= 1.01e-4 for x, y in zip(c[1:4], a)), "%s constants of %s" % (n, k))
            need(0 <= float(a[3]) - float(c[4]) <= 0.011, "%s gap bound of %s" % (n, k)); need(c[5] == "--" and a[4] == "0" or c[5] != "--" and int(a[4]) <= int(c[5]), "%s size of %s" % (n, k))
        need(abs(small - float(c[6])) <= 0.00501, "numerical gap of " + k)
need(seen == 13, "13 rows in the table of the paper (found %d)" % seen)
s = out["spins"]
for x in ("0.7388", "1.3535", "0.6506"):
    need(x in tex and any(l.startswith("ok   B window") and x in l for l in s.splitlines()), "window " + x)
need("outside: x = 0.7387 no bound, x = 1.3538 no bound, v_3 = 0.6507 no bound" in s, "end of the windows")
far = {l.split()[2]: float(l.split()[4]) for l in s.splitlines() if l.startswith("BEYOND")}
need("$1.20$ at $x=0.5$; at $x=0.1$ it is below $0.01$" in tex and abs(far.get("x=0.50", 0) - 1.2) < 0.005 and 0 <= far.get("x=0.10", 1) < 0.01, "gaps outside the region")
print("RESULT paper " + ("FAILED" if problems else "ok")); sys.exit(bool(problems))
