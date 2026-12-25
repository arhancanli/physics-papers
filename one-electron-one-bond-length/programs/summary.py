# Reads the logs and checks (a) that every part ended OK, (b) that for each program separately the intervals, together with
# (0, 1/2) (proved by hand, paper, Section 2), cover (0, infinity) with F < 0, then F' > 0, then F > 0. Usage: summary.py LOGFOLDER
import re, sys, os
from fractions import Fraction as Q
d = sys.argv[1]; bad = 0
def cover(name, parts):
    """parts: (kind, lo, hi); returns the interval that contains the zero, or None"""
    neg = sorted((a, b) for k, a, b in parts if k == '-'); mid = [(a, b) for k, a, b in parts if k == 'm']; pos = sorted((a, b) for k, a, b in parts if k == '+')
    x = Q(0)
    for a, b in neg:
        if a <= x: x = max(x, b)
    pos_lo = min(a for a, b in pos); y = pos_lo
    for a, b in pos:
        if a <= y: y = max(y, b)
    ok = len(mid) == 1 and mid[0][0] <= x < pos_lo <= mid[0][1] and y == 10**9
    print('program', name, ': F < 0 on (0, %.6f], F\' > 0 on [%.6f, %.6f], F > 0 on [%.6f, infinity)' % (x, mid[0][0], mid[0][1], pos_lo) if ok else 'NOT COVERED')
    return ok
for name in 'AB':
    parts = [('-', Q(0), Q(499999, 10**6))]
    for f in sorted(os.listdir(d)):
        if not f.startswith(name.lower()+'_') or not f.endswith('.log'): continue
        s = open(os.path.join(d, f)).read(); res = [l for l in s.splitlines() if l.startswith('RESULT')]
        if not res or re.search(r'FAIL|Error|Traceback', s): print(f, 'FAILED'); bad += 1; continue
        for l in res:
            m = re.search(r"sign ([+-])1 on \[([\d.]+), ([\d.]+)\].* OK$", l)
            if m: parts.append((m[1], Q(m[2])+Q(1, 10**6), Q(m[3])-Q(1, 10**6)))      # printed values are rounded
            m = re.search(r"F' > 0 on \[([\d.]+), ([\d.]+)\].* OK$", l)
            if m: parts.append(('m', Q(m[1])+Q(1, 10**6), Q(m[2])-Q(1, 10**6)))
            m = re.search(r"for all R >= ([\d.]+): OK", l)
            if m: parts.append(('+', Q(m[1])+Q(1, 10**6), Q(10**9)))
            m = re.search(r"point R=([\d.]+) sign of F ([+-])1 ", l)
            if m: print('   program A: sign of F at', m[1], 'is', m[2])
    bad += not cover(name, parts)
c = os.path.join(d, 'controls.log')
if not (os.path.exists(c) and 'RESULT controls OK' in open(c).read()): print('controls FAILED'); bad += 1
print('ALL PARTS OK' if not bad else 'NOT OK: %d' % bad); sys.exit(bad > 0)
