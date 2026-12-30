# Compares stored or new outputs with the numbers printed in the paper.  usage: python3 -I -B check.py LOGDIR [PAPER.tex]      exit code 0: everything agrees
import glob, math, os, re, sys
here = os.path.dirname(os.path.abspath(__file__)); L = sys.argv[1]; tex = open(sys.argv[2] if len(sys.argv) > 2 else glob.glob(os.path.join(here, '..', '*.tex'))[0]).read(); rd = lambda n: open(os.path.join(L, n)).read(); bad = 0; count = 0
def ok(name, cond, info=''):
    global bad, count
    count += 1
    if not cond: bad += 1; print('WRONG:', name, info)
def rows(n):
    r = {}
    for l in rd(n).splitlines():
        m = re.match(r'^\S*\s*([\d.]+)\.\.([\d.]+)\s+share ([\d.]+)\s+(.*)', l)
        if m:
            q = re.search(r'loss <= ([\d.]+)', m[4]); p = re.search(r'up ([+-][\d.]+)\.\.([+-][\d.]+)(?: mm)?,? ?down ([+-][\d.]+)\.\.([+-][\d.]+)', m[4]); b = re.search(r'ball +(\d+) um', m[4]); r[round(float(m[1])), round(float(m[2]))] = (float(m[3]), float(q[1]) if q else None, [float(x) for x in p.groups()] if p else None, int(b[1]) if b else None)
    return r
D = {n: (rows('loop1_%s.log' % n), rows('loop2_%s.log' % n)) for n in ('H', 'Huniform', '107Ag', '109Ag')}
total = {n: [float(re.search(r'all speeds\)? >= ([\d.]+)', rd('loop%d_%s.log' % (i, n)))[1]) for i in (1, 2)] for n in D}
for n, (a, b) in D.items():                                       # the sums again, from the printed rows; spots on the two sides of the strip
    for i, r in enumerate((a, b)):
        s = sum(w*(1-l) for w, l, *_ in r.values() if l is not None); ok('sum %s program %d' % (n, i+1), total[n][i] <= s+3e-3 and s-total[n][i] < 6e-3, (s, total[n][i]))
        for k, (w, l, p, rho) in r.items():
            if l is not None: ok('two spots %s %s' % (n, k), p[0]-rho/1e3 > .0149 and p[3]+rho/1e3 < -.0149, (p, rho))
t = tex.replace('\\,', ''); get = lambda pat, what: [float(x) for x in (re.search(pat, t) or sys.exit('WRONG: text not found: '+what)).groups()]
# Table 1
sec = tex[tex.index('\\label{tab:cert}'):]; sec = sec[:sec.index('\\end{table}')]; atom = None; seen = 0
for l in sec.splitlines():
    m = re.match(r'(.*?) & (\d+)--(\d+) & ([\d.]+) & \$(-?\d+)\$ & (\d+) & ([\d.]+) & ([\d.]+) & \$(\S+)\$ to \$(\S+)\$ & \$(\S+)\$ to \$(\S+)\$', l)
    if not m: continue
    if m[1].strip(): atom = {'H': 'H', '$\\Ag$': '107Ag', '$\\Agn$': '109Ag'}[m[1].strip()]
    k = (int(m[2]), int(m[3])); a, b = D[atom][0].get(k), D[atom][1].get(k); seen += 1
    if not (a and b and a[1] and b[1]): ok('row %s %s' % (atom, k), False, 'not certified in the logs'); continue
    ok('row %s %s' % (atom, k), a[1] <= float(m[7]) < a[1]+.0011 and b[1] <= float(m[8]) < b[1]+.0011 and a[3] == int(m[6]), (a[1], b[1], l)); e = [float(m[i]) for i in (9, 10, 11, 12)]
    ok('end points %s %s' % (atom, k), all(e[0] <= q[2][0] and q[2][1] <= e[1] and e[2] <= q[2][2] and q[2][3] <= e[3] for q in (a, b)), (e, a[2], b[2]))
ok('Table 1 complete', seen == 20, seen)
# statements of Theorem B
top = lambda n, lo, hi: max(max(q[1] if q[1] is not None else 9 for q in (r[k] for r in D[n])) for k in D[n][0] if k[0] >= lo-1 and k[1] <= hi+1)
hm, hmid = get(r'\\loss\\le([\d.]+)\$, and with \$\\loss\\le([\d.]+)\$ from \$3623\$', 'losses of hydrogen'); ok('hydrogen, all speeds', top('H', 3000, 8000) <= hm < top('H', 3000, 8000)+.0011); ok('hydrogen, middle', top('H', 3623, 6380) <= hmid < top('H', 3623, 6380)+.0011)
v, l = get(r'every speed from \$350\$ to \$(\d+)\\ms\$ is covered, with \$\\loss\\le([\d.]+)\$ from \$364\$ to \$751', 'silver'); ok('silver 364 to 751', top('107Ag', 364, 751) <= l < top('107Ag', 364, 751)+.0011); ok('silver, last speed', top('107Ag', 350, v+1) < 1 and min(k[1] for k in D['107Ag'][0] if top('107Ag', k[0], k[1]) < 9 and k[1] > v) == v+1)
h, a7, a9 = [float(x) for x in re.search(r'\n([\d.]+)\\ \\ \(\\text\{hydrogen, \}.*?\\qquad ([\d.]+)\\ \\ .*?\\qquad ([\d.]+)', tex).groups()]
for n, x in (('H', h), ('107Ag', a7), ('109Ag', a9)): ok('beam '+n, x <= min(total[n]) < x+.0011, (x, total[n]))
x = get(r'number for the thermal hydrogen beam is ([\d.]+)', 'uniform')[0]; ok('one width for all speeds', x <= min(total['Huniform']) < x+.0011)
p = get(r'at least ([\d.]+) per cent of all atoms are found in these two spots; for a point body .*? at least ([\d.]+) per cent', 'abstract'); ok('abstract, beams', p[0]/100 <= min(total['H']) and p[1]/100 <= min(total['107Ag'])); p = get(r'with probability at least ([\d.]+) in the ground state', 'abstract')[0]; ok('abstract, single speeds', p <= 1-top('H', 3000, 8000))
# field, controls, classes, tests
f = rd('field.log'); ok('field', all('program %d ' % i in f and re.search(r'program %d .*?: 0 violations' % i, f) for i in (1, 2)) and 'field check: PASSED' in f); m = re.search(r'CONTROL program 2, old sign.*?(\d+) violations.*?y < -3 mm: (\d+) of 60', f); ok('field control fails', m and int(m[1]) > 0 and int(m[2]) == 60)
c = rd('loop1_controls.log').splitlines(); c = [q for q in c if q.startswith('CONTROL')]; ok('controls', len(c) == 6 and c[0].endswith('two spots certified') and all('REFUSED' in q or 'NOT certified' in q for q in c[1:])); z = rows('loop2_zero.log'); ok('zero on the path refused by program 2', len(z) == 30 and all(q[1] is None for q in z.values()) and re.search('levels not separated|may vanish', rd('loop2_zero.log')))
c = rd('class.log'); r = [(float(x), float(y)) for x, y in re.findall(r'RESULT beam.*?>= ([\d.]+) of ALL.*?>= ([\d.]+) of those', c)]; ok('class log', len(r) == 8, len(r)); sec = tex[tex.index('\\label{tab:class}'):]; sec = sec[:sec.index('\\end{table}')]; q = [(float(x), float(y)) for x, y in re.findall(r'\\um\$ & \$([\d.]+)\$ & \$([\d.]+)\$', sec)]
ok('Table of classes', len(q) == 3 and all(q[i][0] <= r[2*i][1] < q[i][0]+.0011 and q[i][1] <= r[2*i+1][0] < q[i][1]+.0011 for i in range(3)), (q, r)); w = get(r'at least \$\\frac14\(1-([\d.]+)\)\$', 'weak field')[0]; e = [float(x) for x in re.findall(r'width [\d.]+ um, ball 62 um: loss <= ([\d.]+)', c)]; ok('weak field', len(e) == 2 and max(e) <= w < max(e)+.0011, (e, w))
ok('tests', 'RESULT tests: PASSED' in rd('tests.log'))
print('%d comparisons, %d wrong' % (count, bad)); sys.exit(1 if bad else 0)
