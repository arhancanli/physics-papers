"""Compares the numbers printed in the paper with the logs.   python check_paper.py TEX LOGDIR"""
import re, sys, os
tex = open(sys.argv[1]).read(); L = sys.argv[2]; bad = 0; rd = lambda n: open(os.path.join(L, n + ".log")).read()
names = {r"\frac12": "1_2", "1": "1_1", r"\frac32": "3_2", "2": "2_1", r"\frac52": "5_2", "3": "3_1", r"\frac72": "7_2", "4": "4_1", r"\frac92": "9_2"}
rows = re.findall(r"^\$([^$]+)\$&([\d.&]+)\\\\", tex, re.M); assert len(rows) == 9
A, B = rd("plaquette-A"), rd("plaquette-B")
def values(text, u):
    t = text.split("CERT U=" + u)[1].split("RESULT")[0]; num = lambda k: float(re.search(re.escape(k) + r"=\[?(-?[\d.]+)", t).group(1))
    g = float(re.search(r"gap g >= ([\d.]+)", t).group(1)); return [g, -num("e44"), -num("e22"), -num("e24"), -num("X"), num("|w|"), num("alpha_*"), num("J'"), num(" c")]
for name, cells in rows:
    c = cells.split("&"); num, den = names[name].split("_")
    for text, u in ((A, num + "/" + den + " "), (B, (num if den == "1" else num + "/" + den) + " ")):
        v = values(text, u); prec = [len(x.split(".")[1]) for x in c]
        good = float(c[0]) <= v[0] and all(abs(float(x) - y) <= .51 * 10 ** -p for x, y, p in zip(c[1:], v[1:], prec[1:])); bad += not good
        if not good: print("differs", name, c, v)
print("table of the plaquette constants: 9 rows compared with both programs")
for f, r, n in (("certificate-A", "0.0903", "24"), ("certificate-B", "0.0924", "34")):
    t = rd(f); good = ("smallest certified ratio " + r) in t and (n + " boxes") in t and r in tex and "$%s$" % n in tex; bad += not good; print(f, "ratio", r, "boxes", n, good)
print("RESULT check_paper %s" % ("OK" if not bad else "FAIL")); sys.exit(bad > 0)
