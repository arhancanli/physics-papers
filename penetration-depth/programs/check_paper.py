# Reads the logs of all programs, checks every test and every control, and checks that the numbers in the paper are the numbers in the logs.
# usage: python3 check_paper.py LOGDIR      exit status 0 only if everything agrees
import math, os, re, sys
here = os.path.dirname(os.path.abspath(__file__)); logs = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, 'logs')
tex = open(os.path.join(here, '..', 'penetration-depth.tex'), encoding='utf-8').read(); bad = []; n = 0
def log(name):
    p = os.path.join(logs, name+'.log')
    if not os.path.exists(p): bad.append('missing log '+name); return ''
    s = open(p, encoding='utf-8').read()
    if name[:7] != 'control' and ('RESULT' not in s or re.search(r'Traceback|STOP|MEMORY', s)): bad.append('incomplete log '+name)
    return s
def ok(cond, what):
    global n; n += 1
    if not cond: bad.append(what)
def num(pat, s, what):
    m = re.search(pat, s)
    if not m: bad.append('not found: '+what); return float('nan')
    return float(m.group(1))
def intex(t, what): ok(t in tex, 'the paper does not contain %s: %s' % (what, t))
# --- constants
for name in ('constants_ball', 'constants_walk'):
    s = log(name)
    for c, lo, hi in (('I_2', .64288, .64289), ('I_3', .4553, .45535)):
        m = re.search(c+r' in \[([\d.]+), ([\d.]+)\]', s); ok(m and lo < float(m.group(1)) <= float(m.group(2)) < hi, name+' '+c)
for name in ('control_ball', 'control_walk'): ok('REFUSED' in log(name), name+' was not refused')
# --- Table 1, both programs; figure
tb, tf = log('table_ball'), log('table_float'); fl = {tuple(l.split()[1:4]): [float(x) for x in l.split('|')[1].split()] for l in tf.splitlines() if l.startswith('ROW')}
rows = [(l.split()[1:4], l.split('|')[1].split()) for l in tb.splitlines() if l.startswith('ROW')]; ok(len(rows) == 7, 'table_ball rows')
for (d, u, g), v in rows:
    intex('$%s$&$%s$&$%s$&$%s$&$%s$&$%s$&$%s$; $[%s,\\,%s]$&$%s$\\\\' % (d, u, g, *v), 'row of Table 1')
    x = fl.get((d, u, g)); ok(x is not None, 'table_float row'); 
    if x: 
        w = [float(t) for t in v]; tol = [1e-3, 1e-3, 3e-3, 3e-2, 1.1e-2, 5e-2, 1.1e-5]
        ok(all(abs(a-b) <= t for a, b, t in zip(w, x, tol)) and w[1] <= x[1] and w[2] >= x[2] and w[3] >= x[3] and w[4] <= x[4] and w[5] >= x[5], 'the two programs differ in the row %s %s %s' % (d, u, g))
ok(all(float(x) > 0 for x in re.findall(r'gives n > (\S+)', tb)) and tb.count('RANGE') == 2, 'range of U/J')
ok(len(re.findall(r'1-0\.91070\*sqrt', tex)) == 2 and abs(2*.45535-.91070) < 1e-9 and len(re.findall(r'1-1\.28578\*sqrt', tex)) == 2 and abs(2*.64289-1.28578) < 1e-9, 'constants in the figure')
# --- first set
s = log('one_flux'); a = num(r'worst found/bound (\S+)', s, 'flux ratio'); c = num(r'no factor: (\S+)', s, 'flux control'); ok(a <= 1 < c and 'gradient check True' in s, 'flux inequality or its control')
intex('ratio of what is needed to what is allowed was $%.2f$' % a, 'flux ratio'); intex('(ratio $%.4f$)' % c, 'flux control')
s = log('one_folding'); ok('fold violations 0' in s, 'folding'); a = num(r'smallest slab/torus (\S+)', s, 'folding ratio'); ok(a >= 1, 'folding ratio'); intex('The smallest ratio of the two sides was $%.2f$' % (math.floor(a*100)/100), 'folding ratio')
c = num(r'CONTROL J not halved, slab U/J 0\.5: ratio (\S+)', s, 'folding control'); ok(c < 1, 'the folding control did not fail'); intex('the inequality fails at $U/J=0.5$ (ratio $%.2f$)' % c, 'folding control')
s = log('one_representation'); ok('representation bad 0' in s and 'S(2) negative: True' in s, 'representation or spin control')
a = num(r'U/J=0\.5 cut=3 .*?\(2 S1\^2\)=(\S+)', s, 'ladder'); c = num(r'U/J=0\.5 cut=1 .*?\(2 S1\^2\)=(\S+)', s, 'ladder control'); ok(a >= 1 > c, 'ladder or its control'); intex('at least $1$; we find $%.4f$' % a, 'ladder'); intex('the ratio is $%.3f$' % c, 'ladder control')
pw = num(r'local power \[.*?, (-[\d.]+)\] expected', s, 'power'); ok(-7.3 < pw < -6.9, 'power')
# --- second set
s = log('two_classical'); ok('B=H outside: failures 0' in s and 'nonlinear violations 0' in s, 'classical limit')
a = num(r'largest LAM/upper (\S+)', s, 'upper'); b = num(r'smallest LAM/lower (\S+)', s, 'lower'); ok(a <= 1 <= b, 'classical bounds'); intex('at most $%.2f$ times the upper bound and comes as close as $%.6f$ times' % (a, b), 'classical ratios')
m = re.search(r'not monotone: g2J=1 .*?: \[(.*?)\]', s); v = [float(x) for x in m[1].split(',')] if m else [0]*5; ok(v[1] == 1.5 and v[3] < v[1]-.01, 'example not monotone'); intex('the mean depth is $%.4f$ at $H=2\\pi$ and $%.4f$ at $H=3\\pi$' % (v[1], v[3]), 'example')
m = re.search(r'local powers \[(.*?)\]', s); q = [float(x) for x in m[1].split(',')] if m else [0]*6; ok(-7.4 < q[4] < -6.9, 'power 2'); intex('local powers $%.2f$ and $%.2f$' % (pw, q[4]), 'powers')
m = re.search(r'CONTROL J=0: depth at N=4,9,40: \[(.*?)\]', s); ok(m and [float(x) for x in m[1].split(',')] == [1.5, 4, 19.5], 'control J=0')
s = log('two_quantum'); ok('quantum violations 0' in s, 'quantum slabs'); m = re.search(r'CONTROL insulator.*?depth ([\d.]+), .*?: ([\d.]+), broken: True', s); ok(m and float(m[1]) > float(m[2]), 'the insulator did not break the upper bound')
if m: intex('the depth on $4\\times3$ sites is $%.3f$' % float(m[1]), 'insulator'); intex('It exceeds $%.3f$' % float(m[2]), 'insulator bound')
ok(s.count('ok=True') >= 25 and 'ok=False' not in s, 'single quantum tests')
def lamN(s, N):
    q = 1+s/2-math.sqrt(s+s*s/4); return (q-q**N)/((1-q)*(1+q**N))
cmp = [(float(u), int(N), float(x.split()[-1])) for u, N, x in re.findall(r'E1 U/J=(\S+) slab (\d)x\d .*?depth\(g2J=1\) \[(.*?)\]', s)]
ok(len(cmp) >= 21 and all(x >= lamN(1, N)-1e-9 for u, N, x in cmp), 'depth against the lower bound')
ok(sum(u <= 1 for u, N, x in cmp) >= 6 and all(x <= lamN(1-2*.64289*math.sqrt(u/2), N) for u, N, x in cmp if u <= 1), 'comparison with the upper bound')
b = [float(x) for y in re.findall(r'b/bound \[(.*?)\]', s) for x in y.split()]; ok(b and max(b) <= 1, 'bulk bound'); intex('the field is at most $%.2f$ of the bound in (d)' % (math.ceil(max(b or [9])*100)/100), 'bulk ratio')
if bad:
    print('\n'.join('BAD '+x for x in bad)); print('CHECK FAILED'); sys.exit(1)
print('CHECK PASSED: %d comparisons' % n)
