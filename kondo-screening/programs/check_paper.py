# Compares the two tables and the numbers in the text of kondo-screening.tex with the logs of the programs.
# usage: python3 -I check_paper.py LOGDIR [control]     ("control" changes one number in the paper and must end with a failure)
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__)); logs = sys.argv[1]
tex = open(os.path.join(here, '..', 'kondo-screening.tex')).read()
log = {n: open(os.path.join(logs, n+'.log')).read() for n in ('blocks_one', 'blocks_two', 'small_chains')}
bad = 0; count = 0
def same(name, paper, value, tol):
    global bad, count
    count += 1
    if not abs(float(paper)-value) <= tol*abs(value)+.6*10**(-len(paper.partition('.')[2])): bad += 1; print("DIFFERENT", name, paper, value)
for n, x in log.items():
    if not re.search(r'^RESULT OK$', x, re.M): bad += 1; print("NO RESULT OK in", n)
def numbers(line): return re.findall(r'-?\d+\.?\d*', re.sub(r'10\^\{-?\d+\}', '', line))
one = 1.5 if len(sys.argv) > 2 else 1.
J = ('3.00', '2.00', '1.40', '1.00', '0.70')
for kind, label in (('half', 'half chain'), ('line', 'infinite chain')):
    for n, word in (('blocks_one', 'one'), ('blocks_two', 'two')):
        row = re.search(r'^%s, program %s (.*)$' % (label, word), tex, re.M).group(1); cells = [c for c in numbers(row)]
        got = {j: float(r) for j, r in re.findall(r'^BLOCK %s J (\S+) r (\S+)' % kind, log[n], re.M)}
        assert len(cells) == len(got) >= 3
        for j, c in zip(J, cells): same("block %s %s J=%s" % (kind, n, j), c, got[j]*one, .01)
field = {n: {j: [float(x) for x in m.split()] for j, m in re.findall(r'^FIELD half J (\S+) .*?: (.*)$', log[n], re.M)} for n in ('blocks_one', 'blocks_two')}
for j, short in (('2.00', '2'), ('1.00', '1'), ('0.70', '0.7'), ('-1.00', '-1')):
    row = re.search(r'^\$J=%s\$ & (.*)$' % re.escape(short), tex, re.M).group(1)
    for c, v in zip(numbers(row), field['blocks_two'][j]): same("field J=%s" % j, c, v, .01)
tol = float(re.search(r'program one agrees within \$(\d+)\\%\$', tex).group(1))/100
for j in field['blocks_two']:
    for a, b in zip(field['blocks_one'][j], field['blocks_two'][j]):
        count += 1
        if abs(a/b-1) > tol: bad += 1; print("PROGRAMS DIFFER", j, a, b)
part = log['small_chains'].split('(b)')[0]
for j in ('2.00', '0.50', '-1.00'):
    v = re.findall(r'n=\d: ([\d.]+)', re.search(r'^  J +%s (.*)$' % re.escape(j), part, re.M).group(1))
    count += 1
    if ',\\ '.join(v) not in tex: bad += 1; print("DIFFERENT small chains J", j, v)
for kind in ('half', 'line'):
    v = re.search(r'^CONTROL %s J -1.00 .* (\S+)$' % kind, log['blocks_two'], re.M).group(1); count += 1
    if '$%.2f$' % float(v) not in tex: bad += 1; print("DIFFERENT control", kind, v)
print("compared", count, "numbers, different:", bad); print("RESULT", "FAIL" if bad else "OK"); sys.exit(1 if bad else 0)
