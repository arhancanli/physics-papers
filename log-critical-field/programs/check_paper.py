# Compares the logs with the numbers in the paper.   usage: check_paper.py LOGFOLDER
import sys, os, re, math, subprocess, tempfile
here = os.path.dirname(os.path.abspath(__file__)); D = sys.argv[1]; tex = open(os.path.join(here, '..', 'lower-critical-field-logarithm.tex')).read(); bad = []
log = lambda n: open(os.path.join(D, n+'.log')).read()
def need(c, w):
    print(('ok      ' if c else 'BAD     ')+w)
    if not c: bad.append(w)
for n in ('constants', 'scales', 'cells', 'labels_one', 'labels_two', 'averages'): need(re.search('^RESULT .*'+n+'.* ok', log(n), re.M) and 'FAILED' not in log(n) and 'Traceback' not in log(n), 'log '+n+' ends with ok')
need('REFUSED' in log('constants_control'), 'control: larger ranges of U/J are refused'); need('RESULT cells FAILED' in log('cells_control') and 'Traceback' not in log('cells_control'), 'control: cut-offs that vary on the cores fail')
c = log('constants')
for d in (3, 2):
    for w in ('lower', 'upper'):
        v = re.search('table d=%d %s (.*)' % (d, w), c)[1].split(); need('&'.join('$%s$' % x for x in v) in tex, 'Table 1, d = %d, %s: %s' % (d, w, ' '.join(v)))
for d, lo, hi in ((2, .64288, .64289), (3, .45534, .45535)):
    a, b = map(float, re.search(r'I_%d in \[(.*), (.*)\]' % d, c).groups()); need(lo < a < b < hi and '%.5f<I_%d<%.5f' % (lo, d, hi) in tex, 'I_%d between %.5f and %.5f' % (d, lo, hi))
m = re.search(r'array A: g2J = (\S+), screening length (\S+), ln = (\S+), companion lower bound (\S+) T, upper bound (\S+) T', c); g, l, n, lo, up = map(float, m.groups())
need(abs(g-1.6e-4) < 5e-6 and round(l) == 79 and 3.8e-9 <= lo < 3.9e-9 and 1.55e-7 < up <= 1.6e-7 and 38 < up/lo < 43 and all(x in tex for x in ('1.6\\cdot10^{-4}', '\\lambda=79', '1.6\\cdot10^{-7}', '3.8\\cdot10^{-9}', 'about $40$')), 'example in SI units')
ln = [float(x) for x in re.findall(r'ln = (\S+),', c)]; need(1 < min(ln) and max(ln) < 6, 'ln lambda of the example arrays between 1 and 6')
need(int(re.search(r'nu >= (\d+)', c)[1]) > 4000 and '$\\ln\\lambda>4000$' in tex, 'threshold above 4000')
a = [tuple(map(float, x)) for x in re.findall(r'difference (\S+); control without costs (\S+)', log('labels_one'))]
need(abs(min(x[0] for x in a)-.013) < 6e-4 and abs(max(x[1] for x in a)+.36) < .006 and '$0.013$' in tex and '$-0.36$' in tex, 'first set, one label')
m = re.search(r'\(must be >=0\): (\S+) \| without label price: (\S+) \| pointer costs x0.6: (\S+)', log('labels_two')); a, b, e = map(float, m.groups()); need(abs(a-.0096) < 6e-5 and abs(b+.027) < 6e-4 and e > 0 and '$0.0096$' in tex and '$-0.027$' in tex, 'second set, two labels')
s = log('scales'); st = [float(x) for x in re.findall(r'a = 0.25 .*2\) = (\S+),', s)]; need(abs(st[-1]-.975) < 6e-4 and '$0.975$' in tex, 'gain per octave, quarter blocks')
s = log('averages'); r1 = min(float(x) for x in re.findall(r'\(pi k ln lam\)=(\S+)', s)); r2 = [float(x) for x in re.findall(r'rho\^2 ln2\)=(\S+)', s)]; r3 = float(re.search(r'smallest ratio (\S+)', s)[1])
need(1.10 <= r1 < 1.11 and abs(r2[1]-.977) < 6e-4 and abs(r2[3]-.994) < 6e-4 and 1.02 <= r3 < 1.03 and all(x in tex for x in ('$1.10$', '$0.977$', '$0.994$', '$1.02$')), 'averages and discs: %.3f, %s, %.3f' % (r1, r2, r3))
m = re.search(r'dense clusters.*net flux (\d+);.*sum\|D_Q\| = (\S+) >=.* = (\S+)', log('cells')); need(m[1] == '8' and abs(float(m[2])-6) < .05 and abs(float(m[3])-5) < .05, 'dense clusters: %s, %s, %s' % m.groups())
with tempfile.TemporaryDirectory() as t:
    subprocess.run([sys.executable, '-I', '-B', os.path.join(here, 'figures.py'), D, t], check=True)
    for f in ('fig-scales.tex', 'fig-constants.tex'):
        num = lambda p: [float(x) for x in re.findall(r'(?<![\w.])-?\d+\.\d+|(?<![\w.])-?\d+', open(p).read())]
        x, y = num(os.path.join(t, f)), num(os.path.join(here, '..', f)); need(len(x) == len(y) and all(abs(p-q) < 2e-2 for p, q in zip(x, y)), 'figure '+f)
print('RESULT paper '+('FAILED' if bad else 'ok')); sys.exit(1 if bad else 0)
