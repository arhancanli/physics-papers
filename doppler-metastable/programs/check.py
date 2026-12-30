# Runs the quick programs, compares with fixed bounds, and finishes with a control that must fail. Usage: python3 check.py BUILD_DIR
import re, subprocess, sys, os
here = os.path.dirname(os.path.abspath(__file__)); build = sys.argv[1]; bad = []
def py(f): return subprocess.run([sys.executable, "-I", "-B", os.path.join(here, f)], capture_output=True, text=True).stdout
def exe(*a): return subprocess.run([os.path.join(build, a[0]), *map(str, a[1:])], capture_output=True, text=True).stdout
def num(pat, s, k=1): return float(re.search(pat, s).group(k))
def test(name, ok, info=""):
    print(("PASS " if ok else "FAIL ") + name + "  " + str(info), flush=True)
    if not ok: bad.append(name)
o = py("set1/operator_identities.py")
test("elimination identity", num(r"identity, max error (\S+)", o) < 1e-12); test("matrix elements, two levels", num(r"elements, max error (\S+)", o) < 1e-12)
test("lower bound of Q", num(r"smallest (\S+)", o) > 0.01, "smallest ratio %s" % num(r"smallest (\S+)", o))
o = py("set1/vector_atom.py")
test("matrix elements, J=0 to 1", num(r"formula error (\S+)", o) < 1e-12); test("weight identity", num(r"identity error (\S+)", o) < 1e-9)
test("cross-axis elements bounded by const/s^2 for any phase", max(float(x) for x in re.findall(r"element <= (\S+)", o)) < 5)
o = py("set2/inequalities.py")
test("decoupled beam for every momentum", all(int(x) == 0 for x in re.findall(r"without decoupled beam (\d+)", o)))
test("drift inequality for phi(sigma)", num(r"\(Lam\*Y6\) = (\S+)", o) < 0, num(r"\(Lam\*Y6\) = (\S+)", o))
rows = {float(a): [float(x) for x in re.findall(r"[\d.]+(?:e[+-]?\d+)?", b.replace("float64", ""))] for a, b in re.findall(r"phase (\S+): s\^2\*\|sum\| = \[([^\]]*)\]", o)}
def inphase(v): return max(v) < 20
test("resonant pairs cancel to 1/s^2, standing waves in phase", inphase(rows[0.0]), rows[0.0])
o = py("set3/exponent.py"); c = num(r"\n\s+0\.5\s+(\S+)", o)
test("exponent c(1/2)", abs(c - 1.0717) < 2e-3, c)
def share(d): return [float(x) for x in re.findall(r"^\s*\S+ (\d\.\d{4}) ", exe("jump", d, 2.5, 1, 400, 100, 10, 4, 7, 12, 100), re.M)]
a, b = share(1), share(3)
test("d=1 stays cold, d=3 does not (t = 1e2 .. 1e5)", min(a) > .98 and b[0] > .95 and b[-1] < .5, (a, b))
print("CONTROL: the same bound with a relative phase pi/2 of the standing waves; here the test has to fail")
ph = [k for k in rows if k > 1][0]; ok = inphase(rows[ph])
print(("PASS " if ok else "FAIL (as required) ") + "resonant pairs with phase %.3f: %s" % (ph, rows[ph]))
if ok: bad.append("control did not fail")
print("RESULT", "ALL TESTS PASSED, CONTROL FAILED AS REQUIRED" if not bad else "PROBLEM: " + ", ".join(bad)); sys.exit(1 if bad else 0)
