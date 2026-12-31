# compares the logs with the numbers printed in the paper. usage: check_paper.py LOGFOLDER [control]
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__)); logs = sys.argv[1]; control = len(sys.argv) > 2
tex = open(os.path.join(here, '..', 'one-lattice-balls.tex'), encoding='utf-8').read()
one = open(os.path.join(logs, 'program_one.log')).read(); two = open(os.path.join(logs, 'program_two.log')).read()
if control: one = one.replace('W  46.83', 'W  46.93')
bad = []; n = 0
def check(ok, what):
    global n
    n += 1
    if not ok: bad.append(what)
for t, name in ((one, 'one'), (two, 'two')): check('RESULT done' in t, 'program %s did not finish' % name)
names = {'box 7': '7', 'box 9': '9', 'box 11': '11', 'box 13': '13', 'random 1': '13, one pin', 'random 4': '13, 4 random pins', 'random 12': '13, 12 random pins',
         'random 40': '13, 40 random pins', 'plate': '13, plate of $25$ pins'}
rows = re.findall(r'B (\S+(?: \d+)?)\s+free\s+(\d+)\s+W\s+([\d.]+)\s+\(F-nf\)/W\s+(-?[\d.]+)\s+typeA/W ([\d.]+)\s+typeB/W ([\d.]+)', one)
check(len(rows) == 9, 'number of rows')
for k, f, W, x, a, b in rows:
    check('%s&%s&%s&$%.3f$&%.2f&%.2f' % (names[k], f, W, float(x), float(a), float(b)) in tex, 'table row ' + k)
f1 = float(re.search(r'per site f = ([\d.]+)', one).group(1)); f2 = float(re.search(r'crystal: f = ([\d.]+)', two).group(1))
check(abs(f1-f2) < 1.1e-3 and '$f=%.3f$' % f1 in tex, 'f'); x2 = re.search(r'\(F-nf\)/W = (-[\d.]+)', two).group(1)
check(rows and abs(float(rows[0][3])-float(x2)) < 1.1e-3 and '$%s$ for the smallest box' % x2 in tex, 'smallest box')
check('twist up to 1.5 rad: largest ratio 4.92' in one and 'at most $4.92$' in tex, 'twist')
check('stackings of six layers: 32, with only even squared distances: 2; smallest misfit of the others 0.6667' in one and '$32$ stackings' in tex, 'stackings')
for w in ('complete star 2, one neighbour missing 13/6, two missing at least 7/3', 'smallest: [4, 6]', 'tetrahedron (4, 6, 6) octahedron (6, 12, 12) star (13, 36, 32)',
          'fixed vectors 1', 'minus sum of (tr A)^2: 0'): check(w in two, w)
print('checks %d, failed %d' % (n, len(bad)), bad[:5]); sys.exit(1 if bad else 0)
