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
num = lambda pat, t: float(re.search(pat, t).group(1)); inp = lambda *w: all(x in tex for x in w)
t, u = rd("paths-A"), rd("paths-B"); good = "edge: 6 hops, on a bent triple: 7 hops" in t and "largest length 10" in t and "at most 3 letters" in t and "large classes 12 hops" in t and "cube: 34 classes, largest distance 12" in u and num(r"edge in 2x2x2: .*?number of hops (\d+)", u) == 6 and num(r"bent triple in 2x2x2: .*?number of hops (\d+)", u) == 7 and num(r"straight triple in 3x2x2: .*?number of hops (\d+)", u) <= 10 and inp("at most $6$ (at most $7$, $10$) hops", "at most $12$ hops"); bad += not good; print("path lengths, both programs", good)
t = rd("certificate-B-list-A"); good = "24 boxes" in t and "certified by program B 0.0905" in t and "0.0905" in tex; bad += not good; print("list of program A certified by program B", good)
t = rd("constants-ball"); good = all(("ok  " + x) in t for x in ("chi/lambda^4 <= 10^10.7", "eps/lambda^2 <= 10^7.8", "density of bad blocks/lambda^6 <= 10^12", "e_* <= 10^-321", "e_*+2chi <= 10^-271.2", "c_2 <= 10^-9", "chi <= 10^-221", "shell constant <= 719", "shell constant of e^(1/4) <= 163", "corners <= 2e-7", "K <= 149", "Phi(s) for |s|>=10^-8 <= 10^-20", "N=71: e_* + 2chi")) and "BAD" not in t; bad += not good; print("constants of Section 7, ball arithmetic", good)
good = inp("10^{10.7}\\lambda^4", "10^{7.8}\\lambda^2", "10^{12}\\lambda^6", "10^{-321}", "10^{-271.2}", "10^{-221}", "719\\,d+163", "2\\cdot10^{-7}", "\\le149", "10^{-20}", "10^{-71}", "m_*=613"); bad += not good; print("the same numbers in the text", good)
a, b = rd("constants-A"), rd("constants-B"); good = num(r"worst chi/lambda\^4 = 10\^([\d.]+)", a) <= 10.7 and num(r"worst eta/lambda\^2 = 10\^([\d.]+)", a) <= 7.8 and num(r"-log10 lambda >= ([\d.]+)", a) <= 71 and num(r"^chi <= 10\^([\d.]+)", b) <= 10.7 and num(r"eta <= 10\^([\d.]+)", b) <= 7.8; bad += not good; print("constants, the two programs with rounded arithmetic", good)
print("RESULT check_paper %s" % ("OK" if not bad else "FAIL")); sys.exit(bad > 0)
