# check_logs.py FOLDER small|all [control] : every certificate that the paper needs has to be present exactly once and to end with OK. With "control" one line is changed, and the check has to fail.
import re, sys, os
folder, what, control = sys.argv[1], sys.argv[2], "control" in sys.argv
rd = lambda n: open(os.path.join(folder, n)).read()
bad = 0; total = 0
def need(name, keys, pattern):
    global bad, total
    text = rd(name)
    if control and name == "star_open_one.log": text = text.replace("p 4 hi [7640/8192, 8610/8192]", "p 4 hi [7640/8192, 8611/8192]", 1)
    lines = [l for l in text.split("\n") if l.startswith("RESULT")]; found = []
    for l in lines:
        m = re.match(pattern, l)
        if m and l.endswith(" OK"): found.append(m.groups())
        else: bad += 1; print("not accepted in", name, l[:160])
    total += len(found)
    if sorted(found) != sorted(keys): bad += 1; print("cases missing or double in", name, len(found), "of", len(keys))
F3, F8 = ["-", "3", "3,4"], ["-", "0", "1", "2", "0,1", "0,2", "1,2", "0,1,2"]; tests = ["hi", "lo"]; halves = ["+1", "-1"]
def one(patch, l, k, closed, iv): return r"RESULT cert patch %s l %d k %d closed (%s) flux (\S+) p (\d+) (hi|lo) %s size \d+ shift \S+ smallest pivot \d.*" % (patch, l, k, re.escape(closed), iv)
def two(patch, l, k, closed, iv, exact): return r"RESULT cert patch %s l %d k %d closed (%s) flux (\S+) half (\S+) (hi|lo) %s size \d+ unit \S+ entries %s shift \S+ smallest pivot \d.*" % (patch, l, k, re.escape(closed), iv, exact)
iv = lambda a, b: r"\[%d/8192, %d/8192\]" % (a, b)
if what == "all":
    need("star_step_one.log", [("n", f, str(p), t) for f in F3 for p in (0, 2, 4, 6, 8, 10) for t in tests], one("19", 2, 0, "n", iv(8108, 8277)))
    need("star_step_two.log", [("n", f, h, t) for f in F3 for h in halves for t in tests], two("19", 2, 0, "n", iv(8108, 8277), "exact"))
need("star_open_one.log", [("-", f, str(p), t) for f in F8 for p in (0, 2, 4, 6, 8) for t in tests], one("13", 2, 0, "-", iv(7640, 8610)))
need("star_open_two.log", [("-", f, h, t) for f in F8 for h in halves for t in tests], two("13", 2, 0, "-", iv(7640, 8610), "exact"))
both = "(?:" + iv(8160, 8226) + "|" + iv(8090, 8290) + ")"
need("decorated_one.log", [("n", f, str(p), t) for f in ("-", "0") for p in (0, 2, 4, 6, 8) for t in tests] + [("-", f, str(p), t) for f in F8 for p in (0, 2, 4, 6, 8) for t in tests], one("13", 1, 1, "n|-", both).replace(re.escape("n|-"), "n|-"))
need("decorated_two.log", [("n", f, h, t) for f in ("-", "0") for h in halves for t in tests] + [("-", f, h, t) for f in F8 for h in halves for t in tests], two("13", 1, 1, "n|-", both, "rounded").replace(re.escape("n|-"), "n|-"))
for n in ("decorated_one.log", "decorated_two.log"):
    for l in rd(n).split("\n"):
        if ("closed n" in l and "[8160/8192, 8226/8192]" not in l) or ("closed -" in l and "[8090/8192, 8290/8192]" not in l): bad += 1; print("wrong interval", l[:120])
for n, k in (("norm_one.log", 3), ("norm_two.log", 3), ("geometry_one.log", 5), ("geometry_two.log", 3), ("explicit_spins.log", 4)):
    r = [l for l in rd(n).split("\n") if l.startswith("RESULT")]; total += len(r)
    if len(r) != k or any(not l.endswith("OK") for l in r): bad += 1; print("bad", n)
if rd("norm_one.log") != rd("norm_two.log"): bad += 1; print("the two norm programs differ")
N = lambda n: re.findall(r"RESULT patch (\d+).*?N = (\d+).*?(\{.*?\})", rd(n))
if N("geometry_one.log") != N("geometry_two.log") or [x[:2] for x in N("geometry_one.log")] != [("19", "43"), ("13", "31")]: bad += 1; print("geometry differs")
ok = (bad == 0) != control
print("RESULT check_logs%s: %d lines accepted, %d problems" % (" (control)" if control else "", total, bad), "OK" if ok else "FAIL"); sys.exit(not ok)
