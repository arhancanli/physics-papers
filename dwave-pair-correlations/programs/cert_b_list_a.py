"""Proposition 5.3 for the list of program A (boxes_a_all.json), certified by program B (cert_b_all.py, cert_b_all.cpp): so the statement "ratio >= 0.0903 for these 24 boxes",
which Section 7 uses, is proved by two programs that share only the list.   python cert_b_list_a.py [remove | quarter]   (altered lists must be refused)"""
import json, math, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.dont_write_bytecode = True
import cert_b_all as B
D = json.load(open(os.path.join(HERE, "boxes_a_all.json")))["d3-half"]; alter = sys.argv[1] if len(sys.argv) > 1 else ""
if alter == "remove": D = D[:5] + D[6:]
if alter == "quarter": D = [[D[0][0], D[0][1][:2] + [D[0][1][2] / 4] + D[0][1][3:]]] + D[1:]
boxes = [((f1, f2, 1 if neg else 0, y1, y2), ("S" if scaled else "U", e, l, nu)) for (f1, f2, y1, y2, neg), (scaled, e, l, nu) in D]
covered = B.cover([b for b, _ in boxes], 0); target = B.q(B.Fr(903, 10000)); low = 9.0; bad = 0
with tempfile.TemporaryDirectory() as tmp:
    exe = os.path.join(tmp, "cells"); subprocess.run([os.environ.get("CXX", "c++"), "-O2", "-std=c++17", "-ffp-contract=off", "-o", exe, os.path.join(HERE, "cert_b_all.cpp")], check=True)
    for b, p in boxes:
        for tol in (1e-6, 1e-7, 2e-8, 4e-9):
            s, _ = B.lower(exe, 0.5, 3, B.q(0), b, p, tol)
            if s > target: break
        if not s > target: bad += 1; print("not certified:", b, p, "%.5f" % float(s.lower()))
        low = min(low, float(s.lower()))
ok = covered and not bad
print("list of program A, %d boxes, square covered %s, smallest ratio certified by program B %.4f, target 0.0903: %s" % (len(boxes), covered, math.floor(low * 1e4) / 1e4, "PROVED" if ok else "NOT PROVED"))
print("RESULT cert_b_list_a %s" % ("OK" if ok else "REFUSED")); sys.exit(0 if ok else 1)
