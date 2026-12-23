"""Compares two logs: same text, numbers equal within 1e-5 (relative or absolute); numbers below 1e-9 in modulus count as zero."""
import re, sys
num = re.compile(r"(?<![A-Za-z_.\d])[-+]?\d+(?:\.\d*)?(?:[eE][-+]?\d+)?")
def read(p): t = open(p).read(); return num.sub("#", t).split(), [float(x) for x in num.findall(t)]
(ta, a), (tb, b) = read(sys.argv[1]), read(sys.argv[2])
same = len(a) == len(b) and ta == tb and all(abs(x - y) <= 1e-5 * max(1, abs(x)) or max(abs(x), abs(y)) < 1e-9 for x, y in zip(a, b))
print("log agrees" if same else "LOG DIFFERS"); sys.exit(0 if same else 1)
