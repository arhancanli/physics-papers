"""Controls: altered input must be refused.   python controls.py plaquette | cube | certificate-A | certificate-B | constants"""
import json, os, shutil, subprocess, sys, tempfile
here = os.path.dirname(os.path.abspath(__file__)); py = [sys.executable, "-I", "-B"]; bad = 0
def refused(name, cmd, word, cwd=here):
    global bad
    r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True); hit = [l for l in r.stdout.split("\n") if word in l]
    good = r.returncode != 0 and bool(hit); bad += not good; print("%s: %s   [%s]" % ("refused" if good else "NOT REFUSED", name, hit[0].strip()[:150] if hit else r.stderr[-200:]), flush=True)
part = sys.argv[1]
if part == "plaquette":
    for prog in ("plaquette_ball.py", "plaquette_integer.py"):
        for arg, what in ((["5", "1"], "U=5"), (["2", "1", "wrong-edge"], "contact between edges of opposite sign"), (["2", "1", "double-alpha"], "ratio 2 alpha_*")): refused("%s, %s" % (prog, what), py + [prog] + arg, "REFUSED")
elif part == "cube":
    refused("cube_search.py, chain of four sites", py + ["cube_search.py", "chain"], "REFUSED")
    with tempfile.TemporaryDirectory() as t:
        exe = os.path.join(t, "cube_union"); subprocess.run([os.environ.get("CC", "cc"), "-O2", "-o", exe, "cube_union.c"], cwd=here, check=True); refused("cube_union.c, chain of four sites", [exe, "4", "1", "1"], "REFUSED")
elif part == "constants":
    for arg, what in ((["N=69"], "lambda = 10^-69"), (["tau=0.0045"], "time slot 0.0045"), (["no-box"], "one box missing")): refused("constants_ball.py, %s" % what, py + ["constants_ball.py"] + arg, "REFUSED")
    for arg, what in ((["remove"], "one box removed"), (["quarter"], "multiplier kappa of one box divided by 4")): refused("cert_b_list_a.py, %s" % what, py + ["cert_b_list_a.py"] + arg, "REFUSED")
    refused("lambda0_a.py, lambda = 10^-69", py + ["lambda0_a.py", "69"], "FAIL")
else:
    X = part[-1].lower(); fn = "boxes_%s_all.json" % X; prog = "cert_%s_all.py" % X; D = json.load(open(os.path.join(here, fn))); S = D["d3-half"]; boxes = S if X == "a" else S["boxes"]
    def variant(new):
        t = tempfile.mkdtemp(); [shutil.copy(os.path.join(here, f), t) for f in ("interval.py", "cert_a_all.py", "cert_b_all.py", "cert_b_all.cpp")]
        json.dump({"d3-half": new if X == "a" else dict(S, boxes=new)}, open(os.path.join(t, fn), "w")); return t
    quarter = lambda b: [b[0], b[1][:2] + [b[1][2] / 4] + b[1][3:]]
    for new, what in ((boxes[:5] + boxes[6:], "one box removed"), ([quarter(b) if i == 0 else b for i, b in enumerate(boxes)], "multiplier kappa of one box divided by 4")):
        t = variant(new); refused("%s, %s" % (prog, what), py + [prog, "d3-half"], "NOT PROVED", t); shutil.rmtree(t)
print("RESULT controls %s %s" % (part, "OK" if not bad else "FAIL")); sys.exit(bad > 0)
