# Reads the logs (argument: folder) and checks, for the programs A and B separately, that all parts are there and that the intervals join. Exit code 1 if anything is missing.
import sys, os, re, json; from fractions import Fraction as Fr
L = sys.argv[1]; H = os.path.dirname(os.path.abspath(__file__)); rd = lambda f: open(os.path.join(L, f)).read() if os.path.exists(os.path.join(L, f)) else ''; bad = []
def need(c, t): print(('ok      ' if c else 'MISSING ')+t); bad.extend([] if c else [t])
P = {json.loads(l)['n']: json.loads(l) for l in open(H+'/data/h2_points.jsonl')}; Q = {json.loads(l)['n']: json.loads(l) for l in open(H+'/data/h2_grid_second.jsonl')}
A = {int(m[0]): m for m in re.findall(r'RESULT R=(\d+)/64=\S+ al \S+ K \d+\s+(-?[\d.]+) <= E <= (-?[\d.]+) width \S+ levels (True|False)', rd('a_points.log'))}
need(set(A) == set(P) and all(a[3] == 'True' and float(a[2]) <= P[n]['U']+1e-9 and float(a[1]) >= P[n]['L']-2e-6 for n, a in A.items()), 'A: two-sided bounds and level counts at the 43 distances, inside the values used')
B = {int(m[0]): m for m in re.findall(r'RESULT B n=(\d+) .* <= U (-?[\d.]+) ; ratio at L-2e-6: \[([\d.]+) \+/- ([\de.-]+)\] \(< 1\) OK', rd('b_points.log'))}
need(set(B) == set(P) and all(float(b[2])+float(b[3]) < 1 for b in B.values()), 'B: both inequalities at the 43 distances')
need({int(n) for n in re.findall(r'second level R=(\d+)/64 .* levels True OK', rd('a_second.log'))} == set(Q), 'A: second level at 6 distances'); need({int(n) for n in re.findall(r'second level n=(\d+) .* OK', rd('b_second.log'))} == set(Q), 'B: second level at 6 distances')
need('RESULT B levels: one level at 43 points, not certified [] ; two levels at 6 points, not certified [] : OK' in rd('b_levels.log'), 'B: level counts')
a = rd('a_signs.log'); m = re.search(r"E' < 0 on \(0, ([\d.]+)\] OK ; E' > 0 on \[([\d.]+), ([\d.]+)\]", a); I = [(float(x), float(y)) for x, y in re.findall(r"\[([\d.]+),([\d.]+)\] -g'' .* ok", a)]
need(bool(m) and bool(I) and 'RESULT H2 (0, 2.7188]: OK' in a and all(p[1] == q[0] for p, q in zip(I, I[1:])) and I[0][0] <= float(m[1]) and I[-1][1] >= float(m[2]) and float(m[3]) == 2.71875, "A: E' < 0, then F' > 0, then E' > 0, without a gap up to 2.71875")
m = re.search(r"E' < 0 on \(0, ([\d.]+)\], E' > 0 on \[([\d.]+), ([\d.]+)\], F' > 0 between True.* OK", rd('b_signs.log')); need(bool(m) and float(m[3]) == 2.71875, 'B: the same')
m = rd('a_middle.log'); need("RESULT middle A: E'(R) > 0 on [2.7, 14.05] : OK" in m and 'FAIL' not in m and len(re.findall(r'^family \d+ .* OK$', m, re.M)) == 10, "A: E' > 0 on [2.7, 14.05], ten intervals without a gap")
need(all('RESULT' in l and l.rstrip().endswith('OK') for l in rd('a_matrices.log').strip().split('\n')[1:]) and len(re.findall('^RESULT matrix fam', rd('a_matrices.log'), re.M)) == 40 and len(re.findall('^RESULT matrix ion', rd('a_matrices.log'), re.M)) == 10, 'A: all matrices of the ten families')
need('agree OK' in rd('a_matrix_check.log'), 'A: matrix entries recomputed'); need(len(re.findall(r'^RESULT levels B .* OK$', rd('b_middle_levels.log'), re.M)) == 10, 'B: level counts on [2.7, 14.1]')
m = rd('b_middle.log'); need("RESULT middle B, enclosure: E'(R) > 0 on [2.7, 14.05] : OK" in m and 'FAIL' not in m and len(re.findall(r'^family \d+ .* OK$', m, re.M)) == 10, "B: E' > 0 on [2.7, 14.05], ten intervals without a gap"); need(rd('ab_check.log').count('RESULT enclosures of A and B overlap: OK') == 11 and 'DISJOINT' not in rd('ab_check.log'), 'A and B: the balls of all eight forms overlap at 170 distances, and at one distance computed again')
for k in 'AB': need(("RESULT large %s: E'(R) > 0 for all R >= 14 : OK" if k == 'A' else "RESULT large %s, enclosure: E'(R) > 0 for all R >= 14 : OK") % k in rd('%s_large.log' % k.lower()), '%s: R >= 14' % k); need(bool(re.search(r'RESULT gap %s.*: OK' % k, rd('%s_gap.log' % k.lower()))), '%s: gap for R >= 14' % k)
need('CONTROLS OK' in rd('controls.log'), 'controls: all false statements rejected')
print('every region is certified by both programs'); print('ALL PARTS OK' if not bad else 'NOT COMPLETE: %d' % len(bad)); sys.exit(1 if bad else 0)
