"""Compares the numbers printed in the paper with those certified by certificate_constants.py, and the quoted test results with the logs. usage: check_paper.py LOGDIR"""
import re, sys, os
here = os.path.dirname(os.path.abspath(__file__)); tex = open(os.path.join(here, "..", "counterflow-rigidity.tex"), encoding="utf-8").read(); src = open(os.path.join(here, "certificate_constants.py"), encoding="utf-8").read(); d = sys.argv[1]
log = lambda n: open(os.path.join(d, n+".log"), encoding="utf-8").read()
bad = 0
def need(name, cond):
    global bad
    print(("ok      " if cond else "FAILED  ")+name); bad += not cond
g = {}
for v in ("thr", "gap", "gst", "want"): exec(re.search(rf"^{v} = .*$", src, re.M).group(0), g)
row = lambda *k: " & ".join(k)
need("table of the constants, thresholds", row(g["thr"][2, 4], g["thr"][3, 4], g["thr"][2, 8], g["thr"][3, 8]) in tex)
need("table of the constants, 2d/kappa", row(g["gap"][2, 4], g["gap"][3, 4], g["gap"][2, 8], g["gap"][3, 8]) in tex)
need("table of the constants, G", row(g["gst"][2, 4], g["gst"][3, 4], g["gst"][2, 8], g["gst"][3, 8]) in tex)
def sci(x): m, e = f"{float(x):.1e}".split("e"); return f"${m}\\cdot10^{{{int(e)}}}$"
for (dd, L), (lo, a, b) in g["want"].items(): need(f"table of energies d={dd} L={L}", f"{dd} & {L} & {lo} & {sci(a)} & {sci(b)}" in tex)
need("abstract", "4.82$ ($d=2$) or $9.64$" in tex and "14.7\\,(t_1+t_2)$ ($d=2$) or $18.7\\,(t_1+t_2)$" in tex)
A, B = log("test_two_layers"), log("test_paths")
need("largest ratio .61 in test A", max(float(x) for x in re.findall(r"\(2\.6\): needed/allowed ([\d.]+)", A)) < .615)
need("control 1.23 in test A", "largest ratio 1.23" in A)
need("3.0e-8 and 0.105 in test A", "common twist pi 2.97e-08" in A and "relative twist pi: 0.1054" in A)
x = [float(v) for v in re.findall(r"is ([\d.e+-]+) of the bound$", B, re.M)]
need("prefactor too large by 400 to 40000 in test B", len(x) == 9 and 1/40000 < min(x) and max(x) < 1/380)
need("8 per cent in test B", all(max(x[i:i+3])/min(x[i:i+3]) < 1.08 for i in (0, 3, 6)))
print("RESULT ok" if bad == 0 else "RESULT failed"); sys.exit(bad != 0)
