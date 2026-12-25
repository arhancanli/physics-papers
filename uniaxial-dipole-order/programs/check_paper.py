# Compares the numbers printed in the paper with the output of the programs.  usage: check_paper.py LOGDIR TEXFILE
import re, sys, math
d, tex = sys.argv[1], open(sys.argv[2]).read(); A, B, S = (open(d+'/'+f).read() for f in ('cert_a.log', 'cert_b.log', 'small_tests.log')); bad = 0
def check(name, cond):
    global bad
    bad += not cond; print(('ok   ' if cond else 'BAD  ')+name)
check('A certified', 'RESULT A all CERTIFIED' in A); check('B certified', 'RESULT B all CERTIFIED' in B); check('tests passed', 'RESULT tests PASSED' in S)
check('controls rejected', A.count('control rejected: True') == 1 and B.count('control rejected: True') == 1)
def table(t): return [(float(x), float(y)) for x, y in re.findall(r'^T0 .*?>= ([\d.]+) .*?Lambda <= ([\d.]+)', t, re.M)]
a, b = table(A), table(B); f3 = lambda x: '%.3f' % (math.floor(x*1000)/1000); c3 = lambda x: '%.3f' % (math.ceil(x*1000)/1000)
rows = re.findall(r'& \$0\.\d\d\$ & ([\d.]+) & ([\d.]+) & ([\d.]+) & ([\d.]+) & \$([\d.]+)\$', tex); check('seven rows in the table of T_0', len(rows) == len(a) == len(b) == 7)
for r, x, y in zip(rows, a, b): check('T_0 row %s' % (r,), r[:4] == (c3(x[1]), c3(y[1]), f3(x[0]), f3(y[0])) and float(r[4]) <= min(x[0], y[0]))
ea, eb = (re.findall(r'^e0 (?!simple).*?in \[([\d.]+), ([\d.]+)\]', t, re.M) for t in (A, B))
for x, y in zip(ea, eb): check('e_0 %s' % (x,), '[%s,\\,%s]' % x in tex and '[%s,\\,%s]' % y in tex and float(x[0]) <= float(y[1]) and float(y[0]) <= float(x[1]))
t1 = re.findall(r'& \$?[\d.]*(?:\\sqrt2)?\$? & \$(0\.\d{5})\$ & \$(0\.\d\d)\$', tex); check('six rows in Table 1', len(t1) == 6)
for r, x, y in zip(t1, ea, a): check('Table 1 %s' % (r,), 0 <= float(x[0])-float(r[0]) < 1e-5 and float(r[1]) <= y[0])
check('ranges', re.search(r'range bct 6/5 <= c/a <= 8/5 : 30 intervals.*True', A) and re.search(r'range hex 9/10 <= c/a <= 71/50 : 29 intervals.*True', A) and len(re.findall(r'^range .*True$', B, re.M)) == 2 and True)
v = re.search(r'simple cubic, minus Jx\s+in \[(-[\d.]+), (-[\d.]+)\]', B).groups(); check('simple cubic %s' % (v,), v[0] == v[1] == '-0.16428884')
ca = [float(x) for x in re.search(r'c/a=1.70: upper bound (-[\d.]+); honeycomb c/a=1.50: (-[\d.]+)', A).groups()+re.search(r'\(bcc\): (-[\d.]+)', A).groups()]
cb = [float(x) for x in re.search(r'bct 1.70 (-[\d.]+), honeycomb 1.50 (-[\d.]+)', B).groups()]; cp = [float(x) for x in re.findall(r'at most \$(-[\d.]+)\$', tex)]
check('controls %s' % (cp,), len(cp) == 3 and all(x <= y for x, y in zip(ca, cp)) and all(x <= y for x, y in zip(cb, cp)))
print('ALL NUMBERS AGREE' if not bad else '%d DISAGREEMENTS' % bad); sys.exit(bad > 0)
