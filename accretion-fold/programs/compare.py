"""usage: compare.py PART NEW_LOG STORED_LOG : verdict of one part, and comparison with the stored log.

The verdict is read from the new log alone.  The comparison (all numbers of the RESULT lines to half a per cent, without times
and counts) is only a test of the installation; other processors may choose slightly different boxes.
"""
import re
import sys

part, new, old = sys.argv[1:4]


def results(name):
    return [line.strip() for line in open(name, errors="replace") if re.match(r"RESULT|CONTROL", line)]


def numbers(line):
    line = re.sub(r"times? [\d. ]+.*$|time \d+ s|cells .*?(?=fold q)|pat \S+|window \S+|cone \S+|smallest relative.*$", "", line)
    return [float(z) for z in re.findall(r"-?\d+\.?\d*(?:[eE][-+]?\d+)?", line)]


lines = results(new)
if not lines:
    sys.exit(print(part, "no RESULT line") or 1)
last = lines[-1]
if part.startswith("a"):
    ok = part == "barotropic" or "PROVED exactly one fold" in last
elif part.startswith("c_"):
    ok = "REFUSED" in last
elif part.startswith("s"):
    ok = "violations 0 " in lines[0] and "violations 0 " not in lines[1]
elif re.match(r"b[\d.]", part):
    ok = "] OK pat LR/LFR " in last
else:
    ok = " done " in last
note = "no stored log"
try:
    stored = results(old)
    same = len(stored) == len(lines)
    for x, y in zip(lines, stored):
        a, b = numbers(x), numbers(y)
        if part.startswith("c_") or x.startswith("CONTROL"):
            continue  # where a wrong claim is refused, and how many violations appear, may differ
        same = same and len(a) == len(b) and all(abs(p - q) <= 5e-3 * max(abs(p), abs(q), 1e-6) for p, q in zip(a, b))
    note = "agrees with the stored log" if same else "DIFFERS from the stored log (see both)"
except FileNotFoundError:
    pass
print(part, "OK" if ok else "NOT OK", "-", note, "-", last[:200])
sys.exit(not ok)
