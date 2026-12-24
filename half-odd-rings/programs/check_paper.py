# usage: check_paper.py <folder with logs> [control]
# Compares every number of Tables 1 and 2 of ../half-odd-rings.tex with the logs and reads the RESULT lines.
# With "control" one number of the paper is changed after reading; the comparison must then fail.
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__)); logs = sys.argv[1]; bad = []; count = 0
tex = open(os.path.join(here, '..', 'half-odd-rings.tex')).read()
if sys.argv[2:] == ['control']: assert '&12.084&10.952&' in tex; tex = tex.replace('&12.084&10.952&', '&12.094&10.952&')
def log(name): return open(os.path.join(logs, name + '.log')).read()
def spin(t): m = re.match(r'\\frac(\d)2$', t); return int(m.group(1)) / 2 if m else float(t)
def compare(what, paper, value):
    global count; count += 1
    if abs(paper - value) > 5.01e-4: bad.append('%s: paper %s, log %s' % (what, paper, value))
for name, end in (('ring_levels', 'RESULT ring_levels: 17 rings, ALL OK'), ('dense_tests', 'RESULT dense_tests: ALL OK'), ('level_order', 'RESULT level_order: ALL OK'), ('pairing_rings', 'RESULT pairing_rings: DONE')):
    t = log(name)
    if t.strip().split('\n')[-1] != end or 'BAD' in t: bad.append('%s did not end with "%s"' % (name, end))
pair = {(float(a), int(b)): float(c) for a, b, c in re.findall(r'^Pair S=(\S+) n=(\d+) .*=(\S+)$', log('pairing_rings'), re.M)}
order = {(k, float(a), int(b)): tuple(map(float, x)) for k, a, b, *x in re.findall(r'^(Heis|Proj) S=(\S+) n=(\d+)  n\*\(e1-E0\)=(\S+)  n\*\(e02-E0\)=(\S+)  Delta_1=(\S+)$', log('level_order'), re.M)}
rings = {(float(a), int(b)): (float(c), float(d)) for a, b, c, d in re.findall(r'^Heis S=(\S+) n=(\d+) .*n\*\(e1-E0\)=(\S+)  n\*\(e02-E0\)=(\S+) ', log('ring_levels'), re.M)}
rows1 = re.findall(r'^\$S=(\\frac\d2|\d)\$&([\d.&]+)\\\\', tex, re.M)
for s, nums in rows1:
    nums = nums.split('&'); assert len(nums) == 8
    for n, x in zip(range(4, 20, 2), nums): compare('Table 1, S=%s, n=%d' % (s, n), float(x), pair[spin(s), n])
rows2 = re.findall(r'^\$(\\frac\d2|\d)\$&(\d+)&([\d.]+)&([\d.]+)&\$?([-+\d.]+)\$?&([\d.]+)&([\d.]+)&\$?([-+\d.]+)\$?\\\\', tex, re.M)
for s, n, *x in rows2:
    y = order['Heis', spin(s), int(n)] + order['Proj', spin(s), int(n)]
    for i in range(6): compare('Table 2, S=%s, column %d' % (s, i + 1), float(x[i]), y[i])
if (len(rows1), len(rows2)) != (4, 5): bad.append('tables not found: %d and %d rows' % (len(rows1), len(rows2)))
both = 0
for (k, s, n), y in order.items():                                 # programs against each other
    if k == 'Heis' and (s, n) in rings:
        both += 1
        if max(abs(y[0] - rings[s, n][0]), abs(y[1] - rings[s, n][1])) > 1.1e-4: bad.append('two programs disagree, Heisenberg S=%g n=%d' % (s, n))
    if k == 'Proj' and (s, n) in pair and y[1] < y[0] - 1e-3:
        both += 1
        if abs(y[1] - pair[s, n]) > 2e-6: bad.append('two programs disagree, projections S=%g n=%d' % (s, n))
print('%d numbers of the paper compared, %d rings computed by two programs' % (count, both))
for b in bad: print('  ' + b)
print('CHECK', 'FAILED' if bad else 'PASSED'); sys.exit(1 if bad else 0)
